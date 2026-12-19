-- Prove2me | Theorems.hex_60.hex_39.Thm_MixedPB_example_2_value_based_and_equal_split
-- name    : MixedPB.example_2_value_based_and_equal_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:13.704481+00:00
-- url     : https://prove2.me/theorems/6039b033-bd2c-5b2b-ac63-9485087a281f
-- title:
--   Example 2: Value-Based and Equal-Split pre-allocations
-- statement:
--   **Example 2: the Value-Based and Equal-Split pre-allocations.**
--
--   Consider the instance of Example 2: four voters, budget $B=32$, and three projects $p_1,p_2,p_3$ with costs $c(p_1)=18$, $c(p_2)=6$, $c(p_3)=9$. The approval sets are
--
--   $$
--   A_1=\{p_1,p_3\},\quad A_2=\{p_1\},\quad A_3=\{p_1,p_2,p_3\},\quad A_4=\{p_2,p_3\},
--   $$
--
--   so $N_{p_1}=\{1,2,3\}$, $N_{p_2}=\{3,4\}$ and $N_{p_3}=\{1,3,4\}$. MES gets budget $B_{\mathrm{MES}}=32$, and the pre-selected set is $P_0=\{p_1,p_2\}$, so the available budget share is $\alpha=(32-24)/32=1/4$. Then:
--
--   1. the threshold value is $v^*=3$, attained by $p_3$;
--   2. the Value-Based payments are $\pi=(6,6,8,2)$;
--   3. their rebalanced budgets are $b=(\tfrac43,\tfrac43,0,\tfrac{16}3)$, with minimum endowment $\tfrac{22}3$ and minimum voter budget share $\alpha_{\text{Value-Based}}=\tfrac{11}{12}$;
--   4. the Equal-Split payments are $\pi=(6,6,9,3)$;
--   5. their rebalanced budgets are $b=(\tfrac53,\tfrac53,0,\tfrac{14}3)$, with minimum endowment $\tfrac{23}3$ and minimum voter budget share $\alpha_{\text{Equal-Split}}=\tfrac{23}{24}$.
--
--   These are the numbers of the running Example 2 in Section 3 (Figure 2(d), 2(e)). They illustrate Proposition 3's ordering $\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}$.
--
--   **Formalization Note** Projects are `Fin 3` ($p_1,p_2,p_3\mapsto 0,1,2$) and voters are `Fin 4` ($1,\dots,4\mapsto 0,\dots,3$). The instance is fixed by hypotheses on an arbitrary `Instance 4 (Fin 3)`, and satisfaction is cost satisfaction, $\mu=c$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 3, Example 2 and Figure 2 (PDF pp. 7-9): Method 3 (Equal-Split: pi = (6,6,9,3), b = (5/3,5/3,0,14/3)) and Method 4 (Value-Based: v* = 3, pi = (6,6,8,2), b = (4/3,4/3,0,16/3)).

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem example_2_value_based_and_equal_split (I : Instance 4 (Fin 3)) (hB : I.budget = 32) (hc : I.cost = ![18, 6, 9])
    (hA : I.approvals = ![{0, 2}, {0}, {0, 1, 2}, {1, 2}]) :
    IsThresholdValue I I.cost 32 {0, 1} 3 ∧
    valueBasedPayment I I.cost {0, 1} 3 = ![6, 6, 8, 2] ∧
    IsRebalanced I (1 / 4) ![6, 6, 8, 2] ![4 / 3, 4 / 3, 0, 16 / 3] ∧
    IsMinimumVoterBudgetShare I ![6, 6, 8, 2] ![4 / 3, 4 / 3, 0, 16 / 3] (11 / 12) ∧
    equalSplitPayment I {0, 1} = ![6, 6, 9, 3] ∧
    IsRebalanced I (1 / 4) ![6, 6, 9, 3] ![5 / 3, 5 / 3, 0, 14 / 3] ∧
    IsMinimumVoterBudgetShare I ![6, 6, 9, 3] ![5 / 3, 5 / 3, 0, 14 / 3] (23 / 24) := by sorry

end MixedPB
