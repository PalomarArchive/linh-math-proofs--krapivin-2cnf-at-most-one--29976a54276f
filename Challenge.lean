module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace KPS2603

/-- Propositional variables (`arXiv:2603.28954v2`, Section 2): the input variables `x_1, …, x_n` are
`Sum.inl i` with `i : Fin n`, and the auxiliary variables `y_1, …, y_m` are `Sum.inr j` with
`j : Fin m`. -/
abbrev Var (n m : ℕ) : Type := Fin n ⊕ Fin m

/-- A literal is a variable with a polarity: `(v, true)` is the positive literal `v` and
`(v, false)` is the negative literal `¬v`. -/
abbrev Lit (n m : ℕ) : Type := Var n m × Bool

/-- A clause is a finite set of literals, read as their disjunction. -/
abbrev Clause (n m : ℕ) : Type := Finset (Lit n m)

/-- A CNF formula is a finite set of clauses, read as their conjunction (Section 2, PDF p. 3:
*"A CNF formula is a set of clauses, each of which is a set of literals, and the size of such a
formula is the number of clauses it contains"*). The size of `φ` is `φ.card`. -/
abbrev Formula (n m : ℕ) : Type := Finset (Clause n m)

/-- The total assignment `a` satisfies the CNF formula `φ`: every clause of `φ` contains a literal
`(v, b)` that `a` makes true, i.e. `a v = b`. -/
def Satisfies {n m : ℕ} (a : Var n m → Bool) (φ : Formula n m) : Prop :=
  ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

/-- The boolean function `AtMostOne(x_1, …, x_n)` (Section 1, PDF p. 1: it *"asserts that at most
one boolean variable `x_i` is true"*): the number of inputs that are true under the input
assignment `τ` is at most one. -/
def AtMostOne {n : ℕ} (τ : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin n => τ i = true).card ≤ 1

/-- CNF encoding (Section 2, Definition 1 "CNF Encoding", PDF p. 4, specialised to
`f = AtMostOne`): the formula `φ` over the inputs `x_1, …, x_n` and the auxiliary variables
`y_1, …, y_m` encodes `AtMostOne` if, for every assignment `τ` of the inputs, `AtMostOne(τ)` holds
if and only if the restricted formula `φ|τ` is satisfiable, i.e. some assignment `σ` of the
auxiliary variables makes `τ ⊔ σ` satisfy `φ`. -/
def EncodesAMO {n m : ℕ} (φ : Formula n m) : Prop :=
  ∀ τ : Fin n → Bool, AtMostOne τ ↔ ∃ σ : Fin m → Bool, Satisfies (Sum.elim τ σ) φ

/-- `φ` is a 2-CNF formula: every clause has at most two literals (the convention of
`arXiv:1704.08934v3`, Section 2.2: *"A CNF formula, each clause of which contains at most `k`
literals, is said to be a `k`-CNF formula"*). -/
def IsTwoCNF {n m : ℕ} (φ : Formula n m) : Prop :=
  ∀ C ∈ φ, C.card ≤ 2

/-- The conjecture of Krapivin, Przybocki and Subercaseaux (`arXiv:2603.28954v2`, Section 6,
PDF p. 15): *"every 2-CNF encoding for AtMostOne has at least `2n + 4√n − o(√n)` clauses"*, i.e.
Chen's product encoding is essentially optimal among 2-CNF encodings.

The `o(√n)` term is spelled out: for every `ε > 0` there is `N` such that for all `n ≥ N`, every
2-CNF encoding of `AtMostOne(x_1, …, x_n)`, with any number `m` of auxiliary variables, has at least
`2n + (4 − ε)√n` clauses. -/
def TwoCNFAtMostOneLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (m : ℕ) (φ : Formula n m),
    IsTwoCNF φ → EncodesAMO φ →
      2 * (n : ℝ) + (4 - ε) * Real.sqrt (n : ℝ) ≤ (φ.card : ℝ)

/-- The pairwise (naive) encoding of `AtMostOne(x_1, …, x_n)` (Section 1, PDF p. 1): one clause
`¬x_i ∨ ¬x_j` for every pair `i < j`, and no auxiliary variable. -/
def pairwiseAMO (n : ℕ) : Formula n 0 :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
    fun p => {(Sum.inl p.1, false), (Sum.inl p.2, false)}

/-- The sequential encoding `φ^s_5` of Kučera, Savický and Vorel (`arXiv:1704.08934v3`,
Section 3.1), with inputs `x_1, …, x_5` (indices `0, …, 4`) and auxiliary variables `y_1, y_2`
(indices `0, 1`):
`(¬x_1 ∨ ¬x_2) ∧ (¬x_1 ∨ y_1) ∧ (¬x_2 ∨ y_1) ∧ (¬y_1 ∨ ¬x_3) ∧ (¬y_1 ∨ y_2) ∧ (¬x_3 ∨ y_2) ∧
(¬y_2 ∨ ¬x_4) ∧ (¬y_2 ∨ ¬x_5) ∧ (¬x_4 ∨ ¬x_5)`. It has `3 · 5 − 6 = 9` clauses. -/
def seqAMO5 : Formula 5 2 :=
  { {(Sum.inl 0, false), (Sum.inl 1, false)},
    {(Sum.inl 0, false), (Sum.inr 0, true)},
    {(Sum.inl 1, false), (Sum.inr 0, true)},
    {(Sum.inr 0, false), (Sum.inl 2, false)},
    {(Sum.inr 0, false), (Sum.inr 1, true)},
    {(Sum.inl 2, false), (Sum.inr 1, true)},
    {(Sum.inr 1, false), (Sum.inl 3, false)},
    {(Sum.inr 1, false), (Sum.inl 4, false)},
    {(Sum.inl 3, false), (Sum.inl 4, false)} }

/-- Chen's product encoding on a `2 × 2` grid (the scheme printed in `arXiv:1704.08934v3`,
Section 3.2: `⋀ (¬x_i ∨ y_{r(i)}) ∧ ⋀ (¬x_i ∨ z_{c(i)}) ∧ AMO(y) ∧ AMO(z)`). The inputs
`x_{1,1}, x_{1,2}, x_{2,1}, x_{2,2}` have indices `0, 1, 2, 3`; the row variables `y_1, y_2` are the
auxiliary variables `0, 1` and the column variables `z_1, z_2` are the auxiliary variables `2, 3`.
The clauses are `¬x_{i,j} ∨ y_i` and `¬x_{i,j} ∨ z_j` for the four cells, then `¬y_1 ∨ ¬y_2` and
`¬z_1 ∨ ¬z_2`. It has `2 · 4 + 1 + 1 = 10` clauses. -/
def productAMO4 : Formula 4 4 :=
  { {(Sum.inl 0, false), (Sum.inr 0, true)},
    {(Sum.inl 0, false), (Sum.inr 2, true)},
    {(Sum.inl 1, false), (Sum.inr 0, true)},
    {(Sum.inl 1, false), (Sum.inr 3, true)},
    {(Sum.inl 2, false), (Sum.inr 1, true)},
    {(Sum.inl 2, false), (Sum.inr 2, true)},
    {(Sum.inl 3, false), (Sum.inr 1, true)},
    {(Sum.inl 3, false), (Sum.inr 3, true)},
    {(Sum.inr 0, false), (Sum.inr 1, false)},
    {(Sum.inr 2, false), (Sum.inr 3, false)} }

/-- Sanity anchor 1 (definition hygiene): the counting definition of `AtMostOne` is the usual
pairwise one, "no two distinct inputs are both true". -/
theorem sanity_atMostOne_iff_pairwise {n : ℕ} (τ : Fin n → Bool) :
    AtMostOne τ ↔ ∀ i j : Fin n, τ i = true → τ j = true → i = j := by
  sorry

/-- Sanity anchor 2 (the textbook encoding is an encoding, Section 1 of the paper): for every `n`
the pairwise formula `⋀_{i<j} (¬x_i ∨ ¬x_j)`, with no auxiliary variable, is a 2-CNF encoding of
`AtMostOne(x_1, …, x_n)`. -/
theorem sanity_pairwise_encodes (n : ℕ) :
    IsTwoCNF (pairwiseAMO n) ∧ EncodesAMO (pairwiseAMO n) := by
  sorry

/-- Sanity anchor 3 (printed value): for `n = 4` the pairwise encoding has `6 = 3 · 4 − 6`
clauses, the minimum size of a 2-CNF encoding of `AtMostOne(x_1, …, x_4)` by Theorem 6.10 of
Kučera–Savický–Vorel (`arXiv:1704.08934v3`). -/
theorem sanity_pairwise_four_card : (pairwiseAMO 4).card = 6 := by
  sorry

/-- Sanity anchor 4 (shape of the target inequality, and why it is only claimed for large `n`):
the instance `n = 4`, `ε = 1` of the inequality in `TwoCNFAtMostOneLowerBound` fails for the
pairwise encoding, since `6 < 2 · 4 + (4 − 1) · √4 = 14`. -/
theorem sanity_bound_fails_at_four :
    ((pairwiseAMO 4).card : ℝ) < 2 * ((4 : ℕ) : ℝ) + (4 - 1) * Real.sqrt ((4 : ℕ) : ℝ) := by
  sorry

/-- Sanity anchor 5 (printed construction with auxiliary variables): the sequential encoding
`φ^s_5` of Kučera–Savický–Vorel (Section 3.1) is a 2-CNF encoding of `AtMostOne(x_1, …, x_5)` with
two auxiliary variables and `9 = 3 · 5 − 6` clauses, one fewer than the pairwise encoding. -/
theorem sanity_seqAMO5 :
    IsTwoCNF seqAMO5 ∧ EncodesAMO seqAMO5 ∧ seqAMO5.card = 9 := by
  sorry

/-- Sanity anchor 6 (the construction named in the conjecture): Chen's product encoding on a
`2 × 2` grid is a 2-CNF encoding of `AtMostOne(x_1, …, x_4)` with four auxiliary variables and
`2 · 4 + 1 + 1 = 10` clauses. -/
theorem sanity_productAMO4 :
    IsTwoCNF productAMO4 ∧ EncodesAMO productAMO4 ∧ productAMO4.card = 10 := by
  sorry

/-- Sanity anchor 7 (the lower-bound side is not vacuous): for `n ≥ 2`, every 2-CNF encoding of
`AtMostOne(x_1, …, x_n)`, with any number of auxiliary variables, contains every literal `¬x_i`,
hence has at least `n / 2` clauses. -/
theorem sanity_two_cnf_size_ge_half {n m : ℕ} (hn : 2 ≤ n) (φ : Formula n m)
    (h2 : IsTwoCNF φ) (h : EncodesAMO φ) : n ≤ 2 * φ.card := by
  sorry

/-- Sanity anchor 8 (clauses are needed): the empty formula encodes `AtMostOne(x_1)`, but for
`n = 2` the empty formula is not an encoding, whatever the number of auxiliary variables. -/
theorem sanity_empty_formula :
    EncodesAMO (∅ : Formula 1 0) ∧ ∀ m : ℕ, ¬ EncodesAMO (∅ : Formula 2 m) := by
  sorry

/-- Sanity anchor 9 (an unsatisfiable formula is not an encoding): a formula that contains the empty
clause does not encode `AtMostOne`, for any `n` and `m`. -/
theorem sanity_empty_clause {n m : ℕ} (φ : Formula n m) (h : (∅ : Clause n m) ∈ φ) :
    ¬ EncodesAMO φ := by
  sorry

/-- Open truth value of `TwoCNFAtMostOneLowerBound`: `true` if every 2-CNF encoding of
`AtMostOne(x_1, …, x_n)` has at least `2n + 4√n − o(√n)` clauses (the conjecture of Krapivin,
Przybocki and Subercaseaux); `false` if for some `ε > 0` there are infinitely many `n` with a 2-CNF
encoding of fewer than `2n + (4 − ε)√n` clauses. -/
def answer : Bool := sorry

/-- Main target: settle the conjecture (`arXiv:2603.28954v2`, Section 6, PDF p. 15) either way,
according to `answer`. -/
theorem main_target :
    if answer then TwoCNFAtMostOneLowerBound else ¬ TwoCNFAtMostOneLowerBound := by
  sorry

end KPS2603

end
