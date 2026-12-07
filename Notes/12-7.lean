/-
Final Meetings:
- Calendar on Collab for 20 minute slots (1-4 PM T/W/Th/Fri)
- Will talk about experience in class
- Get a sense on how participated you were in class
- Will chat about where you've gotten out of this

Breakthrough in mathematics:
- NSA came out and said that all keys should be replaced
  - Longer keys don't fit into HTTP cookies
  - Nobody is confirming details at this point
- Some kind of advancement that threatens utility of cryptographic keys
- A lot of computing depends on mathematics
  - Algos that are fundamental to computing are rooted in abstract mathematics
- Going forward, don't see people coding in Python or Java or other traditional
imperative languages
- Get friendly with abstract mathematics

Specifying ops:
- Practical application into software engineering
- If aim was to implement in Java, how can you still use any of this
- Ex: system with state space: Set Person (pset) and Set Animal (aset)
  aset' and pset' -> State of system after applying operation
  - Would implement "Insert" or "Add"

S.insertPerson (p : Person) :=
  -- spec
  Pre: p ∈ pset

  -- Postcondition
  Post: p ∈ pset'

Typical scenario:
- Programmer who is very efficient and doesn't want to do a lot of work to
satisfy spec could return:
  - Universal set
  - Any set with Ralph
- Specification is not deterministic

- Can specify operations in a way that is non-deterministic
  - Sometimes want a specification that is not deterministic; if you are willing to
  accept any return value of which there might be more than one, that might be
  a good thing
- Repair specification so systems engineers convey meaning:
  - Post:
    1. p ∈ pset'
    2. pset' ⊇ pset
    3. pset' = p ∪ pset
    4. (pset' = p ∪ pset) ∧ (aset' = aset)
      -- Latter is known as a Framing lemma
      -- In many specifications, in general, if you were to write a formal specification
      for a system as simple as this in predicate logic, you will be responsible for writing
      framing lemmas for each operation, and that is impractical.
      -- Many specifications have additional syntax to account for all framing lemmas
        -- Identify state components that operation is allowed to mutate
        -- Anything that is not in the "allowed to be changed" set is not allowed
        to be changed
    5. modifies pset, pset' = pset ∪ p
    6. modifies pset, (p ∈ pset → error) ∨
                      ¬(p ∈ pset) → (pset' = pset ∪ p),
      - Inserting something that is already inserted
      - May get a program that does nothing
      - Primitive operation "error" that raises an exception
      - Object is either in or not in the existing set

Relations:
- In constructive logic of Lean and proof assistants, typical to represent sets
as predicates
- Don't compute with sets, write specifications of sets
  - Sets are specified by membership predicate
- When you have a predicate on one type alpha, then that one argument predicate
can be used to represent the set
- Relation in mathematics is traditionally a set of tuples
  - Person to SS number is set of pairs (person, number)
  - Set is a binary relation from person to number
  - Given relation is universal set of pairs
- Any subset of universal set of pairs
- In Lean, will use the same trick to use n-ary relations:

abbrev Rel (α β : Type*) := α → β → Prop
  - Type* -> Any type universe
    - Just use Type u
  - Ex: Take 2 Nats, return whether one is less than the other
  - Prove a proposition, rather than computing a boolean
  - If proposition is decidable, run a decision to get a bool
- Define Set α as α → Prop
- Actual values in rows of table are elements in relation that you care about
- Define "divides" relation on pairs of natural numbers, assuming first divides the
second one
  - Prop: some k that first element * k = second element
  - Ex: 3 divides 9 → divides 3 9 → 9 = 3k
  - Proof of an existential: witness that makes the proposition true, allowing second
  element of dependent type to be proof that 9 = 3 * k
  - Lean will infer type of k

- Predicate of 2 arguments defining the relation of lists of equal length
  - Relation from List α in first element to List β in second element
  - {1, 2, 3}, {4, 5, 6} satisfies predicate
  - Use "by decide", as relation is decidable
- Pairs where first element is less than the second:
  - (. ≤ .)

- Membership in relation:
  - Need to prove that a k exists that satisfies proposition
  - Ex: divides 3 12 := ⟨4, rfl⟩
    - value, proof of equality

Properties of relations (homogenous binary relations (binary relations over single type))
- Reflexive: every element is related to itself
  - If a relates to a, then a relates to a
def RelReflexive (r : Rel α α) : Prop := ∀ a, r a a
  - For a relation r to be reflexive, pick any binary relation on objects of type α,
  for every object a of type α, a is related to itself (has a proof)

- Symmetric: if a is related to b then b is related to a
def Relsymmetric (r : Rel α α) : Prop := ∀ a b, r a b → r b a
  - Ex: "Friend of" relation

- Antisymmetric: If a is related to b and b is related to a, they're equal
  - For any pair of values, if r a b is true (proof of it), and if r b a is true
    (every relation comes back), then a = b
  - Only way that r can relate a to b and b to a is if they are equal
  - Ex: Less than equal, greater than equal of the same number
def RelAntisymmetric (r : Rel α α) : Prop := ∀ a b, r a b → r b a → a = b

- Asymmetric: if a is related to b, then b is never related to a
  - Ex: less than
  - Ex: 4 > 3 → ¬(3 > 4)
  - Higher order predicate logic of lean allows you to quantify over sets, relations,
  predicates, etc.
def RelAsymmetric (r : Rel α α) : Prop := ∀ a b, r a b → ¬ r b a

- Transitive: r a b and r b c implies r a c
  - a relates to b, b relates to c, then a relates to c
  - Relations transit across chains
  - "Friends" relation is not transitive
def RelTransitive (r : Rel α α) : Prop := ∀ a b c, r a b → r b c → r a c

- Equivalence: Reflexive, symmetric, and transitive
  - Ex: 1 = 1
    - For a, a = a
    - For any a and b, if a = b, then b = a
    - For any a, b, c, if a = b and b = c, then a = c
  - Equivalence relation
  - Ex: Expressions that evaluate to natural numbers
    - If we define equivalence over several expressions, then equivalence relations ensure
    they reduce to the same form
      - Divides all expressions into equivalence classes
  - When you have that partitioning of the same universe into sets of equivalent terms, you
  can use it as a representative of the equivalence class
    - Each equivalence class can be considered as one thing
    - Equivalence classes are modulo the same class
    - Ex: integer mod 10
      - Only 10 possible reduced values
      - All expressions reduce to something in {0, ..., 9}
      - Set of equivalence classes: ℤ / n
def Equivalence' (r : Rel α α) : Prop :=
  RelReflexive r ∧ RelSymmetric r ∧ RelTransitive r

Can quantify over things other than objects of a single set

Partial Order:
- Ex: subset relation
  - {1, 2, 3}
  Cardinality 2: {1, 2} {2, 3} {1, 3}
    - Neither is a subset of the other
  Cardinality 1: {1}, {2}, {3}
    - Related to other subsets
  Empty set: ∅
-/
