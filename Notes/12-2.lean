/-
In set theory, we have operations like S ∩ T, where:

∀(s t : Set α)
  S ∩ T ↔

  - S and T are predicates, turns 2 predicates and turns it into a bigger predicate
  - Constructs an "AND" predicate

For empty set, it would be a function returning false (no object satisfies function)
  fun e : α → False

To represent universal set of objects for type α:
  fun a : α → True

Subset of all even natural numbers:
  fun e : Nat → e % 2 = 0
  - Can also formalize inductively by saying 0 is even, then if n is even, n + 2 is even

Will represent sets as predicates
- ∩ → AND
- ∪ → OR
- ᶜ → NOT
etc.

## Binary relations:
- If you have a type String and type Nat, product is universal set of all pairs
  - Relation that relates every object of type string to every object of type
  Nat
- Binary relation on String and Nat is a *subset of pairs*
  - Power set is any subset of set of pairs
  - Think of it as a set of points on a graph
  - Ex: x² + y² = 1

  In Lean:
  fun x y =>
    x² + y² = 1

Can extend to ternary relations and so on and so forth
Example: set of all triples of natural numbers that are the lengths of
          a right triangle

fun a b c =>
  a² + b² = c²

Example: set of all triples of numbers that are length of sides of equilateral triangles

fun x y z =>
  x = y = z ∧ x != 0

Set of all prime numbers:

fun x =>
  ∀n (n > 1)(n < x) x % n != 0

Set of all strings of length 5:
fun s : String =>
  s.length() == 5


To represent sets, they are represented in design by predicates that take one argument
-/

/-
DeMorgan's Laws: Distribution of AND, OR, and NOT
1) ¬(P ∧ Q) ↔ ¬P ∨ ¬Q
2) ¬(P ∨ Q) ↔ ¬P ∧ ¬Q

Can lift into set theory:
1) (P ∩ Q)ᶜ = Pᶜ ∪ Qᶜ
2) (P ∪ Q)ᶜ = Pᶜ ∩ Qᶜ

If you try to prove equivalence between the two, it would just be .rfl
- Language of set theory is embedded into language of predicate logic in Lean
- Every expression in set theory will correspond to set theory in Lean

| Set operation | Logical meaning | Notation |
|--------------|----------------|---------|
| `∅` (empty set) | `False` | `∅` |
| `Set.univ` (universal set) | `True` | `Set.univ` |
| `insert a s` (insert) | `x = a ∨ s x` | `insert` |
| `{a}` (singleton) | `x = a` | `{a}` |
| `s ∩ t` (intersection) | `s x ∧ t x` | `∩` |
| `s ∪ t` (union) | `s x ∨ t x` | `∪` |
| `sᶜ` (complement) | `¬ s x` | `ᶜ` |
| `s \ t` (difference) | `s x ∧ ¬ t x` | `\` |
| `s ⊆ t` (subset) | `∀ x, s x → t x` | `⊆` |
| `s ⊇ t` (superset) | `∀ x, t x → s x`, i.e. `t ⊆ s` | `⊇` |
| `s ⊂ t` (strict subset) | `(∀ x, s x → t x) ∧ s ≠ t` | `⊂` |
| `s ⊃ t` (strict superset) | `(∀ x, t x → s x) ∧ s ≠ t` | `⊃` |
| `s = t` (equality) | `∀ x, s x ↔ t x` | `=` |
| `s ×ˢ t` (product) | `fun (a, b) => s a ∧ t b` | `×ˢ` |
| `𝒫 s` (powerset) | `fun x => x ⊆ s` | `𝒫` |
-/

/-
Check whether relation is in set or not
- Gives proposition whether it is a pair or not
- Pick out interesting relations
- Ex: every person working under government has SS number
  - Set pairs for SS number
  - If you let any set of pairs into database, could give:
    - Multiple people on SS number,
    - One person multiple SS numbers,
    - One person no SS number, etc.
  -

Bad DB Visual Example:
Name | ID
Joe | 1
Mary | 2
Joe | 4
Tom | 3
Lu | ∅


Domain of definition of relation:
- Object of type "Person"
  - Ex: "Joe, Mary, Tom, Lu"
- Object of type "Nat"
  - 0, 1, 2, 3, 4, etc.
- Table between domains are *subset of pairs* within relation
  - Joe, 1
  - Mary, 2
  - Joe, 4
  - Tom, 3
- Total number of sets = Person ⨯ Nat = INF
- Here, Joe goes to 2 different ID numbers, which is invalid
  - Want relation to have the property that:
    For any given person, there is at most 1 ID number that is assigned
    to them
      - Could have a situation where not every person has an ID number

To formalize (ID Relation):
def sv := ∀(P : Person), (id p = k) ∧ (id p = j) → j = k
- Single-value relation: *Function*
- Call this relation being single-valued
- If proposition is true for a relation, then the relation has the property of being single-valued
-/
-- To model world

inductive Person where
| Lu
| Tom
| Mary
| Joe
open Person

inductive ID : Person → Nat → Prop where
| J1 : ID Joe 1
| J4 : ID Joe 4
| M2 : ID Mary 2
| T3 : ID Tom 3

-- Top level connective is not
example : ¬ ID Joe 3 :=
  fun p => nomatch p

-- EXERCISE: replace "Person" with String in ID and try to replicate

/-
If you want a function that returns multiple values, would need a monatic
function

If you want to represent formally a counterexample to a relation in a function,
need to do it declaratively
-/

-- Key definition
-- abbrev -> Abbreviation
abbrev Rel (α β : Type) := α → β → Prop

-- First argument ≤ 2nd arg
-- By using "abbrev", you don't get a new type
abbrev lePair : Rel Nat Nat := (. ≤ .)

-- Can't do by decide if using "def" for lePair,
-- since you would need a decision procedure for lePair
example : lePair 2 3 := by decide


/-
"by decide"
- Tactic: subroutine that does a lot of proving for you
- "by" → gets you into tactic mode
- "decide" → looks for a typeclass Decidable P
  - If there is such a typeclass, it will compute the true or false answer
  - There is a function that can be used to determine whether it is true or false
  without constructing a proof

See E-17 for tactic replacements for predicate logic

norm-num: evaluates and verifies concrete numerical goals
- Ex: x² + 5 = some other expression, can use by norm_num to construct a proof

ring: Proves inequalities that hold in every commutative semiring by taking both
sides of inequality and normalizes them

abel: ring for structure with no multiplication at all

linarith: Linear combination of hypotheses that contradicts native goal outright

omega: decision procedure for linear arith

aesop: general-purpose automated proof search; big search in proof space
-/
