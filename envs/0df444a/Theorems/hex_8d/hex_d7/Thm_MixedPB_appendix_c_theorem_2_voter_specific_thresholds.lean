-- Prove2me | Theorems.hex_8d.hex_d7.Thm_MixedPB_appendix_c_theorem_2_voter_specific_thresholds
-- name    : MixedPB.appendix_c_theorem_2_voter_specific_thresholds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:44.493757+00:00
-- url     : https://prove2.me/theorems/8dd7624d-0fae-5107-87ff-34e0f6931055
-- title:
--   Theorem 2 with voter-specific threshold values (Appendix C)
-- statement:
--   **Theorem 2 with voter-specific threshold values (Appendix C).** Replacing the universal threshold $v^*$ of the Value-Based method by per-voter thresholds $v^*_i$ keeps the proportionality guarantee of Theorem 2, now with respect to the weakly larger minimum voter budget share.
--
--   Let $\mathcal R$ be a mixed voting rule containing an MES stage with budget $B_{\mathrm{MES}}$, pre-selected set $P_0$ and available budget share $\alpha=(B_{\mathrm{MES}}-c(P_0))/B$. Use cost satisfaction, so $v(q)=|N_q|$. For each voter $i$, define the voter-specific threshold value
--
--   $$
--   v^*_i=\max_{p\in A_i\cap(P\setminus P_0)}\bigl\{v(p)\ \big|\ c(U(p))+c(p)\le B_{\mathrm{MES}}\bigr\},
--   $$
--
--   or $v^*_i=0$ if no such project exists, where $U(p)=\{q\in P_0: v(p)\le v(q)\}$. The stage-(1) payments are
--
--   $$
--   \pi_i=\sum_{q\in P_0\cap A_i}\frac{c(q)}{\max\{v(q),v^*_i\}} .
--   $$
--
--   Let $(b_i)$ be the rebalanced MES budgets for share $\alpha$, let $\alpha'$ be the resulting minimum voter budget share (Definition 9), assume $\alpha\le\alpha'$, and let MES run from $P_0$ with budgets $(b_i)$. Then the outcome of $\mathcal R$ satisfies $\alpha'$-budget EJR+ up to any project.
--
--   The paper states that per-voter thresholds "weakly improve upon the minimum voter budget share of the Value-Based method ... without sacrificing the guarantees in Theorems 2 and 5". This theorem establishes the claim for Theorem 2. Its proof adapts Case 2 of the original argument: the equal-split payments on the upper contour $U(p)$ are replaced by the voters' actual payments for $U(p)$.
--
--   **Formalization Note** The per-voter thresholds are a function `w : Fin n → ℝ` characterized by the hypothesis `hw`, and `hπ` fixes the payments. The pre-allocation profile, minimum voter budget share and mixed-rule hypotheses are exactly those of `theorem_2_value_based_ejr_plus`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C (PDF p. 31): voter-specific threshold values v*_i, 'without sacrificing the guarantees in Theorems 2 and 5'; Theorem 2 (PDF p. 11)

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem appendix_c_theorem_2_voter_specific_thresholds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, I.cost q / max (projectValue I I.cost q) (w i))
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by sorry

end MixedPB
