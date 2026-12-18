-- Prove2me | Theorems.hex_5b.hex_ae.Thm_MixedPB_corollary_1_multiwinner_guarantees
-- name    : MixedPB.corollary_1_multiwinner_guarantees
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:56.686895+00:00
-- url     : https://prove2.me/theorems/5baea5d4-f60a-5ce9-b96b-e4821523f9ab
-- title:
--   Corollary 1 — the three multiwinner guarantees
-- statement:
--   On unit-cost multiwinner instances with integer rule budgets, Theorem 1 yields $\alpha$-budget EJR+, Theorem 2 yields $\alpha_{Value-Based}$-budget EJR+, and Greedy first from empty followed by MES Equal-Split yields $\alpha_{Equal-Split}$-budget EJR+.
--
--   Differences from the source:
--   - reading: the third bullet's mixed input → empty initial preselection; reason: inherited from Theorem 3's proof.
--   - reading: EJR+ voter groups → nonempty groups; reason: excludes the unsatisfiable empty-group reading.
--   - encoding: the real floor → `Int.floor`; reason: exact floor of $|N'|\alpha B/n$.
-- source:
--   arXiv:2606.23320v2, Corollary 1, PDF p. 17

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Corollary 1, PDF p. 17.  Multiwinner instances have unit costs, an integer budget
and integer rule budgets (Section 7.1).  The three bullets retain their different method
hypotheses; the third uses Greedy first from the empty initial set. -/
theorem corollary_1_multiwinner_guarantees :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      IsMultiwinnerInstance I → IntegerBudgets budgets →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R B_MES pre mesOut →
      AvailableShare I B_MES pre α → IsPreallocationProfile I pre α π b →
      IsNullPayment π → IsCostMESOutcome I pre b mesOut →
      MultiwinnerEJRPlus I α final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      IsMultiwinnerInstance I → IntegerBudgets budgets →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R B_MES pre mesOut →
      AvailableShare I B_MES pre α → IsPreallocationProfile I pre α π b →
      IsValueBasedPayment I I.cost B_MES pre π vstar →
      IsMinimumVoterBudgetShare I π b αV → α ≤ αV →
      IsCostMESOutcome I pre b mesOut → MultiwinnerEJRPlus I αV final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ),
      IsMultiwinnerInstance I → IntegerBudgets (B_G :: B_MES :: laterBudgets) →
      IsMixedExecution I (GreedyR :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final →
      GreedyR I B_G ∅ = pre → IsGreedyOutcome I .standard B_G ∅ pre →
      MESR I B_MES pre = mesOut → IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre ((B_MES - costSet I pre) / I.budget) π b →
      IsMinimumVoterBudgetShare I π b αE → IsCostMESOutcome I pre b mesOut →
      MultiwinnerEJRPlus I αE final) := by sorry

end MixedPB
