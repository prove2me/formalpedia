-- Prove2me | Theorems.hex_ac.hex_ac.Thm_MixedPB_corollary_2_ex_ante_budget_increase
-- name    : MixedPB.corollary_2_ex_ante_budget_increase
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:47.535935+00:00
-- url     : https://prove2.me/theorems/acac5b63-282e-5d48-a414-175923a2da5b
-- title:
--   Corollary 2 — ex-ante budget increase preserves all three guarantees
-- statement:
--   For every $x\in\mathbb N$ and $\beta>0$, ex-ante MES reruns the complete pre-allocation at share $\alpha+x\beta/B$. Null, Value-Based, and Greedy-then-Equal-Split retain the three guarantees of Theorems 1-3 with parameter $\alpha_{M+}$, and every method satisfies $\alpha+x\beta/B\le\alpha_{M+}\le(B_{MES}+x\beta)/B$.
--
--   Differences from the source:
--   - encoding: MES_M(x) → the ex-ante pre-allocation relation with threshold recomputation at the increased budget; reason: this is Appendix D's selected variant.
--   - reading: Theorem 3 clause → Greedy first from empty and exactly two projects; reason: inherited from Theorem 3.
-- source:
--   arXiv:2606.23320v2, Corollary 2, PDF p. 31

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Corollary 2, PDF p. 31.  `MES_M(x)` is the ex-ante variant: the complete
pre-allocation, including `v*`, is recomputed at `B_MES + xβ`. -/
theorem corollary_2_ex_ante_budget_increase :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (P₀ : Finset P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I P₀ + α * I.budget →
      IsExAnteIncrease I P₀ α β x π b →
      IsMinimumVoterBudgetShare I π b αPlus →
      IncreasedShare I α β x ≤ αPlus ∧
        αPlus ≤ (B_MES + (x : ℝ) * β) / I.budget) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b → IsNullPayment π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P)
      (B_MES α β αPlus vstar : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b →
      IsValueBasedPayment I I.cost (B_MES + (x : ℝ) * β) pre π vstar →
      IsMinimumVoterBudgetShare I π b αPlus → IncreasedShare I α β x ≤ αPlus →
      IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES α β αPlus : ℝ) (x : ℕ)
      (laterBudgets : List ℝ) (pre mesOut final : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: (B_MES + (x : ℝ) * β) :: laterBudgets) ∅ final →
      GreedyR I B_G ∅ = pre → IsGreedyOutcome I .standard B_G ∅ pre →
      MESR I (B_MES + (x : ℝ) * β) pre = mesOut →
      IsExAnteIncrease I pre α β x π b → IsEqualSplitPayment I pre π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlusK I αPlus 2 final) := by sorry

end MixedPB
