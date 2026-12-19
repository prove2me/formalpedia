-- Prove2me | Theorems.hex_c1.hex_c1.Thm_MixedEFM_ef1_envyFreeable_exists
-- name    : MixedEFM.ef1_envyFreeable_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:12:52.642747+00:00
-- url     : https://prove2.me/theorems/c1c1f3ab-c24c-5b7a-84fe-ad0658e6bf7e
-- title:
--   Theorem 4.2 (existence) — EF1 and envy-freeable allocations of mixed goods and chores exist
-- statement:
--   This is the existence half of Theorem 4.2.
--
--   Let $N$ be a nonempty finite set of agents and $M$ a finite (possibly empty) set of indivisible items. Each agent $i\in N$ has an additive utility $u_i$ given by arbitrary real item values $u_i(t)\in\mathbb R$, so an item may be a good for one agent and a chore for another. Then there is an allocation $A=(A_i)_{i\in N}$ of all items that is simultaneously
--
--   1. **EF1**: for all $i,j\in N$, either $u_i(A_i)\ge u_i(A_j)$ or there is an item $t\in A_i\cup A_j$ with $$u_i(A_i\setminus\{t\})\ge u_i(A_j\setminus\{t\});$$
--   2. **envy-freeable**: there are payments $p_i\ge 0$ with $u_i(A_i)+p_i\ge u_i(A_j)+p_j$ for all $i,j\in N$.
--
--   Together with Theorem 3.2 this yields the existence of EFM allocations (Theorem 4.1). It is also the existence statement underlying the polynomial-time algorithm of Theorem 4.2.
--
--   **Formalization Note** Agents and items are finite types; an allocation is an owner function, so every item is allocated exactly once and empty bundles are allowed.
-- source:
--   Aziz, Lu, Mackenzie, Suzuki, Fair Division with Indivisible Goods, Chores, and Cake, arXiv:2511.04891v2, p. 12, Theorem 4.2 (first sentence)

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

theorem ef1_envyFreeable_exists {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item] (I : Model Agent Item) :
    ∃ A : Allocation Agent Item, Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A := by sorry

end MixedEFM
