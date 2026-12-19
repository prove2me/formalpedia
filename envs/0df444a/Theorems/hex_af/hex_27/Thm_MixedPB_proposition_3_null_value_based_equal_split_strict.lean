-- Prove2me | Theorems.hex_af.hex_27.Thm_MixedPB_proposition_3_null_value_based_equal_split_strict
-- name    : MixedPB.proposition_3_null_value_based_equal_split_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:40:41.991504+00:00
-- url     : https://prove2.me/theorems/af27f435-d98f-52fe-9aa7-e14a3565819a
-- title:
--   Proposition 3 is strict: $\alpha^{Null}<\alpha^{VB}<\alpha^{ES}$ can occur
-- statement:
--   The first two inequalities of Proposition 3 can be strict at the same time:
--   $$
--   \alpha=\alpha^{\text{Null}}<\alpha^{\text{Value-Based}}<\alpha^{\text{Equal-Split}}.
--   $$
--
--   Consider $n=3$ voters, instance budget $B=10$, and two projects:
--   1. $p_0$ of cost $2$, approved by voter $1$;
--   2. $p_1$ of cost $1$, approved by voters $2$ and $3$.
--
--   Pre-select $P_0=\{p_0\}$ and give MES the budget $B_{\text{MES}}=8$. The available budget share is then $\alpha=(8-2)/10=\tfrac35$. Under cost satisfaction the values are $v(p_0)=1$ and $v(p_1)=2$, and the threshold value is $v^*=2$, attained by $p_1$.
--
--   The three pre-allocation methods produce the following stage-1 payments $\pi$, where only voter $1$ pays:
--   - Null: $\pi=(0,0,0)$;
--   - Value-Based: $\pi_1=c(p_0)/\max\{v(p_0),v^*\}=1$, so $\pi=(1,0,0)$;
--   - Equal-Split: $\pi_1=c(p_0)/|N_{p_0}|=2$, so $\pi=(2,0,0)$.
--
--   Rebalancing the MES budget $\alpha B=6$ equalizes all endowments in each case. The resulting minimum voter budget shares are
--   $$
--   \alpha^{\text{Null}}=\tfrac35=\alpha,\qquad \alpha^{\text{Value-Based}}=\tfrac{7}{10},\qquad \alpha^{\text{Equal-Split}}=\tfrac45.
--   $$
--
--   Proposition 3 orders these shares weakly. The example shows that the improvement of each method over the next weaker one can be genuine.
--
--   **Formalization Note** The pre-allocation profiles are `IsPreallocationProfile` (feasible payments followed by rebalancing, Definition 7). The shares are `IsMinimumVoterBudgetShare` (Definition 9), and the payments are `IsNullPayment`, `IsValueBasedPayment` (with $\mu=c$) and `IsEqualSplitPayment`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 3 (ordering of the minimum voter budget shares alpha = alpha^Null <= alpha^VB <= alpha^ES <= alpha^MS), Definitions 7 and 9; strictness of the first two inequalities.

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem proposition_3_null_value_based_equal_split_strict :
    ∃ (I : Instance 3 (Fin 2)) (P₀ : Finset (Fin 2)) (B_MES α vstar : ℝ)
      (πN πV πE bN bV bE : Fin 3 → ℝ) (sN sV sE : ℝ),
      AvailableShare I B_MES P₀ α ∧
      IsNullPayment πN ∧ IsValueBasedPayment I I.cost B_MES P₀ πV vstar ∧
      IsEqualSplitPayment I P₀ πE ∧
      IsPreallocationProfile I P₀ α πN bN ∧ IsPreallocationProfile I P₀ α πV bV ∧
      IsPreallocationProfile I P₀ α πE bE ∧
      IsMinimumVoterBudgetShare I πN bN sN ∧ IsMinimumVoterBudgetShare I πV bV sV ∧
      IsMinimumVoterBudgetShare I πE bE sE ∧
      sN = α ∧ sN < sV ∧ sV < sE := by sorry

end MixedPB
