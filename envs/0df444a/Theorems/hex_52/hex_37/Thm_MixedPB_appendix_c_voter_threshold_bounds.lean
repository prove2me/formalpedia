-- Prove2me | Theorems.hex_52.hex_37.Thm_MixedPB_appendix_c_voter_threshold_bounds
-- name    : MixedPB.appendix_c_voter_threshold_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:20:46.692941+00:00
-- url     : https://prove2.me/theorems/523772b5-9fac-5b96-af1c-dcc3164b62ce
-- title:
--   Voter-specific threshold values: $v^*_i\le v^*$ and $\alpha_{VB}\le\alpha_{VB\prime}\le\alpha_{ES}$
-- statement:
--   **Voter-specific threshold values (Appendix C).**
--
--   Let $I$ be a participatory-budgeting instance with an additive satisfaction function $\mu>0$, project values $v(p)=|N_p|\mu(p)/c(p)$, MES budget $B_{\mathrm{MES}}$ and pre-selected set $P_0$. A project $p\notin P_0$ is *threshold-eligible* if $c(U(p))+c(p)\le B_{\mathrm{MES}}$, where $U(p)=\{q\in P_0: v(q)\ge v(p)\}$. Let $v^*$ be the threshold value: the largest value of an eligible project, or $0$ if there is none. For each voter $i$ let $v^*_i$ be the voter-specific threshold value, the largest value of an eligible project in $A_i$, or $0$ if there is none:
--
--   $$
--   v^*_i=\max_{p\in A_i\cap(P\setminus P_0)}\{v(p)\mid c(U(p))+c(p)\le B_{\mathrm{MES}}\}.
--   $$
--
--   Consider the three payment profiles
--
--   $$
--   \pi^{\mathrm{VB}}_i=\sum_{p\in A_i\cap P_0}\frac{\mu(p)}{\max\{v(p),v^*\}},\qquad
--   \pi^{\mathrm{VB}'}_i=\sum_{p\in A_i\cap P_0}\frac{\mu(p)}{\max\{v(p),v^*_i\}},\qquad
--   \pi^{\mathrm{ES}}_i=\sum_{p\in A_i\cap P_0}\frac{c(p)}{|N_p|},
--   $$
--
--   and, for a budget share $\alpha$, let $\alpha_{\mathrm{VB}}$, $\alpha_{\mathrm{VB}'}$ and $\alpha_{\mathrm{ES}}$ be the minimum voter budget shares of their rebalanced budget profiles (Definitions 7 and 9). Then:
--
--   1. $v^*_i\le v^*$ for every voter $i$;
--   2. $\alpha_{\mathrm{VB}}\le\alpha_{\mathrm{VB}'}\le\alpha_{\mathrm{ES}}$.
--
--   These are the two remarks of Appendix C: the per-voter threshold values weakly improve the minimum voter budget share of the Value-Based method, and the improvement is bounded from above by $\alpha_{\text{Equal-Split}}$.
--
--   **Formalization Note** The voter-specific threshold is given by a hypothesis characterizing $v^*_i$ (no eligible project in $A_i$ and $v^*_i=0$, or $v^*_i$ is attained by an eligible project in $A_i$ and bounds all of them), in the same style as the platform definition `IsThresholdValue`.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Appendix C (Voter-Specific Threshold Values for the Value-Based Pre-Allocation Method), PDF pp. 31-32: definition of v*_i, "Note that v*_i <= v* for every voter", and "the resulting minimum voter budget share will be bounded from above by alpha_Equal-Split".

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem appendix_c_voter_threshold_bounds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (B_MES : ℝ)
    (P₀ : Finset P) (vstar : ℝ) (hv : IsThresholdValue I μ B_MES P₀ vstar)
    (vi : Fin n → ℝ)
    (hvi : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ p) ∧ vi i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ p ∧ projectValue I μ p = vi i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ q → projectValue I μ q ≤ vi i))
    (α : ℝ) (b b' bE : Fin n → ℝ) (αV αV' αE : ℝ)
    (hb : IsRebalanced I α (valueBasedPayment I μ P₀ vstar) b)
    (hb' : IsRebalanced I α
      (fun i => ∑ p ∈ P₀ ∩ I.approvals i, μ p / max (projectValue I μ p) (vi i)) b')
    (hbE : IsRebalanced I α (equalSplitPayment I P₀) bE)
    (h1 : IsMinimumVoterBudgetShare I (valueBasedPayment I μ P₀ vstar) b αV)
    (h2 : IsMinimumVoterBudgetShare I
      (fun i => ∑ p ∈ P₀ ∩ I.approvals i, μ p / max (projectValue I μ p) (vi i)) b' αV')
    (h3 : IsMinimumVoterBudgetShare I (equalSplitPayment I P₀) bE αE) :
    (∀ i, vi i ≤ vstar) ∧ αV ≤ αV' ∧ αV' ≤ αE := by sorry

end MixedPB
