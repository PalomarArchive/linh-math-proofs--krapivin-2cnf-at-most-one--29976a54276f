module

public import Defs
public import AMOKey
public import AMOStep
public import AMOReg
public import AMOAnalysis
public import AMOLemma2
public import AMOLemma4

@[expose] public section

namespace KPS2603

/-- The conjecture of Krapivin, Przybocki and Subercaseaux is true. -/
def answer : Bool := true

/-- Every 2-CNF encoding of `AtMostOne(x_1, …, x_n)` has at least `2n + 4√n − o(√n)` clauses
(`PROOF.md`, Corollary 10): Proposition 7 (`Step.step`, with Lemma 2 `pos_two` and Lemma 4
`few_neg_smaller`) feeds the numeric induction of Theorem 9 (`numeric_bound`). -/
theorem main_target :
    if answer then TwoCNFAtMostOneLowerBound else ¬ TwoCNFAtMostOneLowerBound := by
  rw [if_pos (show answer = true from rfl)]
  intro ε hε
  obtain ⟨N, hN⟩ := numeric_bound ε hε
  refine ⟨N, fun n hn m φ h2 henc => ?_⟩
  exact hN (Step.R n m)
    (fun k s hk hR => Step.step n m
      (fun φ S h2 hone htwo => pos_two φ S h2 hone htwo)
      (fun φ h2 y b hocc hN => few_neg_smaller φ h2 y b hocc hN) k s hk hR)
    n φ.card hn
    ⟨φ, Finset.univ, h2, Step.enc_of_encodes henc, by simp, rfl⟩

end KPS2603

end
