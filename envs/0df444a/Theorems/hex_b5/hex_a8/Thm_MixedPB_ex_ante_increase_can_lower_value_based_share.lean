-- Prove2me | Theorems.hex_b5.hex_a8.Thm_MixedPB_ex_ante_increase_can_lower_value_based_share
-- name    : MixedPB.ex_ante_increase_can_lower_value_based_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:37.022715+00:00
-- url     : https://prove2.me/theorems/b5a890dd-be59-5345-8efb-5e933a60911b
-- title:
--   Ex-ante budget increase can lower the Value-Based minimum share
-- statement:
--   Raising the MES budget can **lower** the minimum voter budget share of the Value-Based method. So the ex-ante budget-increase variant of Appendix D is not monotone in its parameter.
--
--   There is an instance with cost satisfaction, pre-selected projects $P_0$, an MES budget $B_{MES}$ and an increment $\beta>0$ such that:
--
--   - the available shares are $\alpha=(B_{MES}-c(P_0))/B\ge0$ and $\alpha'=(B_{MES}+\beta-c(P_0))/B$;
--   - the threshold values are $v^*$ for $B_{MES}$ and $v'^*$ for $B_{MES}+\beta$;
--   - $b$ and $b'$ are the rebalanced profiles of the corresponding Value-Based payments, with minimum voter budget shares $s$ and $s'$;
--
--   and yet
--   $$
--   s'<s .
--   $$
--
--   Concretely: take $n=3$, $B=40$, project $q_0$ (cost $10$, approved by voter $1$) and project $p'$ (cost $31$, approved by all voters), with $P_0=\{q_0\}$, $B_{MES}=30$ and $\beta=1$.
--
--   - Under $B_{MES}=30$ no project is eligible, so $v^*=0$. Voter $1$ pays the full $10$, and $s=3/4$.
--   - Under $B_{MES}=31$ the project $p'$ becomes eligible, so $v'^*=3$. Voter $1$ pays only $10/3$, and $s'=73/120<3/4$.
--
--   The paper's example before Proposition 9 exhibits the same effect (a drop from $1$ to $0.605$). This statement isolates it on a small instance.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (ex-ante budget increase recomputes the Value-Based threshold; example before Proposition 9 with alpha dropping from 1 to 0.605); arXiv 2606.23320v2

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem ex_ante_increase_can_lower_value_based_share :
    ∃ (I : Instance 3 (Fin 2)) (pre : Finset (Fin 2)) (B_MES β α α' v v' : ℝ)
      (b b' : Fin 3 → ℝ) (s s' : ℝ),
      0 < β ∧ 0 ≤ α ∧
      AvailableShare I B_MES pre α ∧ AvailableShare I (B_MES + β) pre α' ∧
      IsThresholdValue I I.cost B_MES pre v ∧
      IsThresholdValue I I.cost (B_MES + β) pre v' ∧
      IsRebalanced I α (valueBasedPayment I I.cost pre v) b ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre v) b s ∧
      IsRebalanced I α' (valueBasedPayment I I.cost pre v') b' ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre v') b' s' ∧
      s' < s := by sorry

end MixedPB
