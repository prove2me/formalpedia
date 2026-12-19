-- Prove2me | Theorems.hex_89.hex_49.Thm_ChoresWMMS_two_chores_ef1_one_each
-- name    : ChoresWMMS.two_chores_ef1_one_each
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:19:06.954036+00:00
-- url     : https://prove2.me/theorems/894975fb-0b56-5b85-afb9-4634f9bee213
-- title:
--   Two chores, two agents: an allocation is weighted EF1 iff each agent gets one item
-- statement:
--   This is the remark about Table 1 in the introduction (p. 2): "any EF1 allocation has to allocate one item to each agent. This is because if both items are given to $a_1$, even after removing one item from her bundle, she would still have one item left, while $a_2$ would have none." It also covers the converse statement that "allocating item $e_1$ to $a_2$ and $e_2$ to $a_1$ is considered fair according to ... EF1".
--
--   Consider two agents $a_1,a_2$ with positive weights $w_1,w_2$ and two chores $e_1,e_2$ with positive costs $v_i(e)>0$, as in both valuation profiles of Table 1 when $0<\epsilon<1$. An allocation $(A_1,A_2)$ is weighted EF1 (for chores) if for all agents $i\ne j$ with $A_i\ne\emptyset$ there is an item $e\in A_i$ with
--
--   $$
--   \frac{v_i(A_i\setminus\{e\})}{w_i}\le\frac{v_i(A_j)}{w_j}.
--   $$
--
--   Then an allocation is weighted EF1 if and only if each agent receives exactly one item.
--
--   In particular, in the right profile of Table 1 no EF1 allocation gives both items to $a_1$, although, as $\epsilon\to0$, $a_1$ is responsible for almost everything. The unique WMMS allocation does give both items to $a_1$. This is the paper's motivation for WMMS.
--
--   **Formalization Note** Agents and items are `Fin 2`. An allocation is a map `A : Fin 2 → Fin 2` from items to agents, and "each agent receives exactly one item" is `A 0 ≠ A 1`. The weighted-EF1 condition is written out in the statement.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1, p. 2 and Table 1: 'any EF1 allocation has to allocate one item to each agent. This is because if both items are given to a1, even after removing one item from her bundle, she would still have one item left, while a2 would have none.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem two_chores_ef1_one_each (I : Instance (Fin 2) (Fin 2)) (hw : ∀ i, 0 < I.w i)
    (hv : ∀ i e, 0 < I.v i e) (A : Fin 2 → Fin 2) :
    (∀ i j, i ≠ j → (bundle A i).Nonempty →
      ∃ e ∈ bundle A i, I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j) ↔
    A 0 ≠ A 1 := by sorry

end ChoresWMMS
