import Mathlib.Order.BooleanAlgebra.Set

/-
Set Theory:
- First-order
- Prop Logic
  - Model Checkers
- Alloy
- ∀, ∃

Finite Field: Usual laws, but there are only a finite number of values over which
values are defined.
- Ex: Integers mod 5, integers mod 2 (0, 1), etc.
- If you pick a large prime number, you are working in a districtized grid
  - Lattices

CIRG: Lattice system may have been broken (i.e. proven to be cracked)
- If you break one of the more secure cryptosystems, any site can be cracked
- Very serious situation

Computational complexity of naive algorithm for matrix multiplication: n³
- For years, people have been looking for improved algorithms
- Over last couple of days, found a proof for algo with complexity n^(9/4)
  - Can have matrices with values from any field

Expressiveness of higher order logic with inductive definitions and dependent types
that let you do all of this.
- Statements that knock out theorems are only a few lines long
- The way that it'll change the world for the better is that the advances in mathematics
will lead to advances in engineering of real-world systems

Type Theory:
- Calculus of inductive constructions (CIC)
  - Ex: Proof term

Still need to cover:
- Set theory
- Relations
  - Ex: relational database (table)
    - 1 column: set of objects
    - 2 columns: relations between things that are connected to each other
    - 3 columns: 3-way relation
  - Relational database is a set of relations that you can use to model your
  world with a set of operations over those relations
- Don't take set theory as axiomatic foundation; embed language of Lean into type theory
  - Obvious generalization of way that we represent sets into type theory

How to represent sets in Lean?
- Represent sets as predicates
  - Set α := α → Prop
    - Set of objects of type α to propositions about them
  - Ex: Set of Friendly Dogs:

def friendlyDogs : Set Dog :=
  fun d : Dog → Friendly d
-/

inductive Dog : Type where
  | Fido
  | Susie
  | Tammy
  | Cork
  | Bonnie

open Dog

def Friendly (d: Dog) : Prop :=
  d = Dog.Fido ∨ d = Dog.Bonnie

/-
- Can look at predicate as propositional logic predicate or a predicate as a set
of things
- In this case, it defines the Friendly set {Fido, Bonnie}
- Given lineup, can begin to write theorems
-/

/-
Friendly Susie: Apply Friendly to Susie
- d is formal parameter, Susie is actual parameter
- To eval function application, take function, substitute formal parameter for
actual parameter, and evaluate
  - In this case, object is not in set, so it doesn't satisfy membership predicate
-/

theorem FidoIsFriendly : Friendly Fido :=
  Or.inl (Eq.refl Fido)  -- A == A
  -- Refl takes 1 value and gives proof that value equals itself
  -- rfl is defined so it not only infers type of value, but the value itself

theorem NotFriendlySusie : ¬(Friendly Susie) :=
-- Proof by negation
  --(Friendly Susie → False)
  --B=A ∨ B=E → False
  --False → False
    -- Assume you are given the argument (h: B=A ∨ B=E)
    -- False
      -- Neither disjunct is true
  -- With a proof of a disjunction (P ∨ Q), h is a proof of B=A or B=E
    -- Will need to do case analysis on h
  -- Here, we've been able to use predicate to represent set of objects of type
  -- Dog
  fun (h : Friendly Susie) =>
    match h with
    | Or.inl sisf => nomatch sisf
    | Or.inr sisb => nomatch sisb

def White (d : Dog) : Prop :=
  d = Fido ∨ d = Tammy

def FriendlyAndWhite (d : Dog) :=
  Friendly d ∧ White d

-- A == A ∨ A == C
theorem FidoIsWhite : (White Fido) :=
  Or.inl rfl

-- Fido in Set of Friendly Dogs ∩ Set of White dogs
theorem FidoFriendlyAndWhite : (FriendlyAndWhite Fido) :=
  And.intro
    FidoIsFriendly
    FidoIsWhite

-- Between now and Wednesday, know how to write these proofs
-- Ex: Compliment: x is not in S; S is represented as predicate, so ¬S x
