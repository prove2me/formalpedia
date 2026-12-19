-- Prove2me | Theorems.hex_c2.hex_5f.Thm_MixedPB_voter_specific_thresholds_strict_improvement
-- name    : MixedPB.voter_specific_thresholds_strict_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:09.333943+00:00
-- url     : https://prove2.me/theorems/c25fa04e-b578-5fdf-871c-0f6fa44a35fb
-- title:
--   Voter-specific thresholds can strictly raise the minimum voter budget share
-- statement:
--   Voter-specific threshold values can **strictly** increase the minimum voter budget share. Appendix C of the paper only claims a weak improvement.
--
--   There is an instance with cost satisfaction and the following data:
--
--   - pre-selected projects $P_0$ and MES budget $B_{MES}$, with available share $\alpha=(B_{MES}-c(P_0))/B\ge 0$;
--   - the universal threshold value $v^*$ of the Value-Based method;
--   - voter-specific thresholds $(w_i)$ satisfying the Appendix C definition: $w_i$ is the largest value of an eligible project approved by $i$, or $0$ if there is none.
--
--   Let $s_V$ be the minimum voter budget share of the Value-Based method, i.e. of payments $\sum_{q\in P_0\cap A_i}c(q)/\max\{v(q),v^*\}$ after rebalancing. Let $s$ be that of the voter-specific variant, with payments $\sum_{q\in P_0\cap A_i}c(q)/\max\{v(q),w_i\}$. Then
--   $$
--   s_V<s .
--   $$
--
--   Concretely: take $n=3$ voters, $B=10$, and projects $q_0$ (cost $2$, approved by voter $1$) and $q_1$ (cost $1$, approved by voters $2$ and $3$), with $P_0=\{q_0\}$ and $B_{MES}=8$. Then $v^*=2$ (from $q_1$), and $w=(0,2,2)$. The Value-Based payments are $(1,0,0)$, giving $s_V=7/10$. The voter-specific payments are $(2,0,0)$, giving $s=4/5$.
--
--   **Formalization Note** The witness instance is constructed in the proof. Rebalanced profiles are computed with the full-equalization lemma for rebalancing.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C ('We can weakly improve upon the minimum voter budget share of the Value-Based method by defining a set of per-voter threshold values'); arXiv 2606.23320v2

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem voter_specific_thresholds_strict_improvement :
    ∃ (I : Instance 3 (Fin 2)) (pre : Finset (Fin 2)) (B_MES α vstar : ℝ)
      (w b bV : Fin 3 → ℝ) (s sV : ℝ),
      AvailableShare I B_MES pre α ∧ 0 ≤ α ∧
      IsThresholdValue I I.cost B_MES pre vstar ∧
      (∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
        ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
            projectValue I I.cost p = w i) ∧
          ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
            projectValue I I.cost q ≤ w i)) ∧
      IsRebalanced I α (valueBasedPayment I I.cost pre vstar) bV ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre vstar) bV sV ∧
      IsRebalanced I α (fun i => ∑ q ∈ pre ∩ I.approvals i,
        I.cost q / max (projectValue I I.cost q) (w i)) b ∧
      IsMinimumVoterBudgetShare I (fun i => ∑ q ∈ pre ∩ I.approvals i,
        I.cost q / max (projectValue I I.cost q) (w i)) b s ∧
      sV < s := by sorry

end MixedPB
