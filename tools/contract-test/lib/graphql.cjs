const fs = require('node:fs');
const path = require('node:path');
const {
  buildSchema,
  graphql,
  getNamedType,
  isEnumType,
  isInputObjectType,
  isListType,
  Kind,
  isNonNullType,
  isScalarType,
  isUnionType,
  parse,
  print,
  separateOperations,
  typeFromAST,
  validate,
  visit
} = require('graphql');
const { addMocksToSchema } = require('@graphql-tools/mock');

function operationFiles(directory) {
  if (!fs.existsSync(directory) || !fs.statSync(directory).isDirectory()) {
    throw new Error(`GraphQL directory not found: ${directory}`);
  }
  const files = [];
  function walk(current) {
    for (const entry of fs.readdirSync(current, { withFileTypes: true })) {
      const file = path.join(current, entry.name);
      if (entry.isDirectory()) walk(file);
      else if (entry.isFile() && entry.name.endsWith('.graphql')) files.push(file);
    }
  }
  walk(directory);
  if (!files.length) throw new Error(`No GraphQL operations found in: ${directory}`);
  return files.toSorted((left, right) => (left < right ? -1 : left > right ? 1 : 0));
}

function inputValue(type, depth = 0, ancestors = new Set()) {
  if (depth > 8) return undefined;
  if (isNonNullType(type)) return inputValue(type.ofType, depth, ancestors);
  if (isListType(type)) {
    const item = inputValue(type.ofType, depth + 1, ancestors);
    return item === undefined ? undefined : [item];
  }
  if (isEnumType(type)) return type.getValues()[0].value;
  if (isInputObjectType(type)) {
    if (ancestors.has(type)) return undefined;
    const nestedAncestors = new Set(ancestors).add(type);
    return Object.fromEntries(
      Object.values(type.getFields()).flatMap((field) => {
        const value = inputValue(field.type, depth + 1, nestedAncestors);
        if (value === undefined) {
          if (isNonNullType(field.type)) {
            throw new Error(`Recursive required GraphQL input: ${String(field.type)}`);
          }
          return [];
        }
        return [[field.name, value]];
      })
    );
  }
  if (type.name === 'Boolean') return true;
  if (type.name === 'Int' || type.name === 'Float') return 1;
  return scalarValue(type.name);
}

function scalarValue(name) {
  if (name === 'DateTime') return '2026-01-02T03:04:05+00:00';
  if (name === 'Time') return '12:34:56';
  if (name === 'Duration') return 'PT1S';
  if (name === 'Decimal') return '1';
  if (name === 'Long') return 1;
  if (name === 'Percentage') return 20;
  if (name === 'HttpOrHttpsUrl' || name === 'HttpsUrl') return 'https://example.com';
  return 'contract-value';
}

function makeMocks(schema) {
  const mocks = {
    String: () => 'contract-value',
    ID: () => 'contract-id',
    Int: () => 1,
    Float: () => 1,
    Boolean: () => true
  };
  for (const type of Object.values(schema.getTypeMap())) {
    if (type.name.startsWith('__')) continue;
    if (isEnumType(type)) mocks[type.name] = () => type.getValues()[0].value;
    if (isScalarType(type) && !Object.hasOwn(mocks, type.name))
      mocks[type.name] = () => scalarValue(type.name);
  }
  return mocks;
}

function outerUnionTypes(schema, operation, document) {
  const unions = new Set();
  const fragments = new Map(
    document.definitions
      .filter((definition) => definition.kind === Kind.FRAGMENT_DEFINITION)
      .map((definition) => [definition.name.value, definition])
  );
  const rootType = {
    query: schema.getQueryType(),
    mutation: schema.getMutationType(),
    subscription: schema.getSubscriptionType()
  }[operation.operation];
  function walk(selectionSet, parentType, insideUnion, visitedFragments) {
    for (const selection of selectionSet.selections) {
      if (selection.kind === Kind.FIELD) {
        const field = parentType.getFields?.()[selection.name.value];
        if (!field || !selection.selectionSet) continue;
        const type = getNamedType(field.type);
        const union = isUnionType(type);
        if (union && !insideUnion) unions.add(type.name);
        walk(selection.selectionSet, type, insideUnion || union, visitedFragments);
      } else if (selection.kind === Kind.INLINE_FRAGMENT) {
        const type = selection.typeCondition
          ? schema.getType(selection.typeCondition.name.value)
          : parentType;
        walk(selection.selectionSet, type, insideUnion, visitedFragments);
      } else if (selection.kind === Kind.FRAGMENT_SPREAD) {
        const fragment = fragments.get(selection.name.value);
        if (!fragment || visitedFragments.has(fragment.name.value)) continue;
        walk(
          fragment.selectionSet,
          schema.getType(fragment.typeCondition.name.value),
          insideUnion,
          new Set(visitedFragments).add(fragment.name.value)
        );
      }
    }
  }
  walk(operation.selectionSet, rootType, false, new Set());
  return unions;
}

function sampledMember(type, seed) {
  let hash = 2166136261;
  for (const character of seed) hash = Math.imul(hash ^ character.charCodeAt(0), 16777619);
  return type.getTypes()[(hash >>> 0) % type.getTypes().length].name;
}

async function makeGraphqlCases(directory, schemaFile) {
  const schema = buildSchema(fs.readFileSync(schemaFile, 'utf8'));
  const cases = [];
  for (const file of operationFiles(directory)) {
    const document = parse(fs.readFileSync(file, 'utf8'));
    const errors = validate(schema, document);
    if (errors.length)
      throw new Error(`${file}: ${errors.map((error) => error.message).join('; ')}`);
    const separated = separateOperations(document);
    for (const operation of document.definitions.filter(
      (node) => node.kind === Kind.OPERATION_DEFINITION
    )) {
      if (!operation.name) throw new Error(`Unnamed GraphQL operation: ${file}`);
      const name = operation.name.value;
      if (cases.some((testCase) => testCase.operationId === name)) {
        throw new Error(`Duplicate GraphQL operation name: ${name}`);
      }
      const rootFields = operation.selectionSet.selections.filter(
        (selection) => selection.kind === Kind.FIELD
      );
      if (rootFields.length !== 1 || operation.selectionSet.selections.length !== 1) {
        throw new Error(`Expected one root field for typed GraphQL operation: ${name}`);
      }
      const variables = Object.fromEntries(
        (operation.variableDefinitions || []).map((definition) => [
          definition.variable.name.value,
          inputValue(typeFromAST(schema, definition.type))
        ])
      );
      const query = print(separated[name]);
      const outerUnions = outerUnionTypes(schema, operation, separated[name]);
      const withTypenames = print(
        visit(separated[name], {
          SelectionSet(node) {
            if (
              node.selections.some(
                (selection) =>
                  selection.kind === Kind.FIELD && selection.name.value === '__typename'
              )
            )
              return undefined;
            return {
              ...node,
              selections: [
                ...node.selections,
                { kind: Kind.FIELD, name: { kind: Kind.NAME, value: '__typename' } }
              ]
            };
          }
        })
      );
      const pending = [{}];
      const seenChoices = new Set();
      const coveredMembers = new Set();
      const emitted = new Set();
      while (pending.length) {
        const choices = pending.shift();
        const choiceKey = JSON.stringify(
          Object.entries(choices).toSorted(([a], [b]) => a.localeCompare(b))
        );
        if (seenChoices.has(choiceKey)) continue;
        seenChoices.add(choiceKey);
        const selected = new Map();
        const mocks = makeMocks(schema);
        for (const type of Object.values(schema.getTypeMap())) {
          if (!isUnionType(type)) continue;
          mocks[type.name] = () => {
            const member = outerUnions.has(type.name)
              ? choices[type.name] || type.getTypes()[0].name
              : sampledMember(type, `${name}:${choiceKey}:${type.name}`);
            if (outerUnions.has(type.name)) selected.set(type.name, member);
            return { __typename: member };
          };
        }
        const mockSchema = addMocksToSchema({
          schema,
          mocks,
          mockGenerationBehavior: 'deterministic'
        });
        const typedResponse = await graphql({
          schema: mockSchema,
          source: withTypenames,
          operationName: name,
          variableValues: variables
        });
        if (typedResponse.errors?.length)
          throw new Error(
            `${file}: ${typedResponse.errors.map((error) => error.message).join('; ')}`
          );
        const response = await graphql({
          schema,
          source: query,
          rootValue: typedResponse.data,
          operationName: name,
          variableValues: variables
        });
        if (response.errors?.length)
          throw new Error(`${file}: ${response.errors.map((error) => error.message).join('; ')}`);
        const branch = [...selected]
          .map(([unionName, member]) => `${unionName}.${member}`)
          .join(':');
        if (!emitted.has(branch)) {
          emitted.add(branch);
          const caseId = `graphql:${name}${branch ? `:${emitted.size}` : ''}`;
          for (const invocation of ['typed', 'raw']) {
            cases.push({
              id: `${caseId}:${invocation}`,
              operationId: name,
              documentStem: path.basename(file, '.graphql'),
              invocation,
              variableNames: (operation.variableDefinitions || []).map(
                (definition) => definition.variable.name.value
              ),
              rootField: rootFields[0].alias?.value || rootFields[0].name.value,
              method: 'POST',
              path: '/graphql',
              parameters: [],
              body: { query, variables },
              hasRequestBody: true,
              status: 200,
              response: { data: JSON.parse(JSON.stringify(response.data)) },
              ...(invocation === 'typed'
                ? { mockResponse: { data: JSON.parse(JSON.stringify(typedResponse.data)) } }
                : {}),
              responseUnspecified: false,
              responseHeaders: {}
            });
          }
        }
        for (const [unionName, member] of selected) {
          coveredMembers.add(`${unionName}:${member}`);
          for (const alternative of schema.getType(unionName).getTypes()) {
            if (!coveredMembers.has(`${unionName}:${alternative.name}`)) {
              pending.push({ ...choices, [unionName]: alternative.name });
            }
          }
        }
      }
    }
  }
  return cases;
}

module.exports = { makeGraphqlCases };
