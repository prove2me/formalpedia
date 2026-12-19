-- Prove2me | Theorems.hex_56.hex_f5.Thm_MixedPB_equal_split_strong_ejr_plus_of_voter_thresholds_le_values
-- name    : MixedPB.equal_split_strong_ejr_plus_of_voter_thresholds_le_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:02:41.914873+00:00
-- url     : https://prove2.me/theorems/56f55337-368f-5a9b-8a17-a59a810bc374
-- title:
--   Equal-Split satisfies Strong EJR+ under voter-specific threshold conditions
-- statement:
--   The Equal-Split pre-allocation method guarantees Strong EJR+ whenever each voter's own threshold value is at most the value of every pre-selected project the voter approves.
--
--   Let $I$ be a participatory-budgeting instance with satisfaction values $\mu>0$, and let $v(q)=|N_q|\mu(q)/c(q)$. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$, rebalanced into budgets $b$ (Definition 7);
--   - minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $v_i^*$ be the voter-specific threshold values of Appendix C. Assume
--   $$
--   v_i^*\le v(q)\qquad\text{for every voter } i \text{ and every } q\in P_0\cap A_i .
--   $$
--   Then the final outcome satisfies $\alpha_E$-budget Strong EJR+ up to any project (Definition 11).
--
--   This weakens the hypothesis of the universal-threshold version, which requires $v^*\le v(q)$ for all $q\in P_0$, because $v_i^*\le v^*$. It is the voter-specific counterpart of the Section 6.3 observation that Equal-Split and Value-Based coincide when all pre-selected projects have value at least the threshold. No assumption relating $\alpha$ and $\alpha_E$ is needed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Method 3 (Equal-Split), Section 6.3 observation (Equal-Split = Value-Based when values exceed the threshold), Appendix C (voter-specific thresholds), Theorem 5; arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_strong_ejr_plus_of_voter_thresholds_le_values
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p ∧
          projectValue I G.μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre q →
          projectValue I G.μ q ≤ w i))
    (hle : ∀ i, ∀ q ∈ pre ∩ I.approvals i, w i ≤ projectValue I G.μ q)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αE final := by sorry

end MixedPB
