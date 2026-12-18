-- Prove2me | Theorems.hex_9d.hex_2a.Thm_MixedPB_exists_rebalanced
-- name    : MixedPB.exists_rebalanced
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:32.004746+00:00
-- url     : https://prove2.me/theorems/9d2a79a0-a352-5439-b675-cf5e6fc2b04a
-- title:
--   Rebalancing is well defined: a rebalanced budget profile exists
-- statement:
--   **Rebalancing is well defined.**
--
--   Let $\pi\in\mathbb R^n$ be any payment profile, $B>0$ the instance budget, and $\alpha\ge0$. Then there is a voter-budget profile $b$ such that:
--   1. $b_i\ge0$ for every voter $i$, and $\sum_i b_i=\alpha B$;
--   2. $b$ maximizes the minimum endowment $\min_i(\pi_i+b_i)$ among all profiles satisfying 1.
--
--   This is the rebalancing step of Definition 7. It guarantees that every pre-allocation method, including Equal-Split, MES-Style and Value-Based, yields a voter-budget profile for MES. Such a profile is given by water-filling: choose the level $L$ with
--   $$\sum_i\max\{L-\pi_i,0\}=\alpha B$$
--   and set $b_i=\max\{L-\pi_i,0\}$.
--
--   **Formalization Note** `IsRebalanced I α π b` bundles the budget-profile conditions with the existence of a minimum endowment `L` that no other budget profile of the same total can exceed.
-- source:
--   arXiv:2606.23320v2, Definition 7 (pre-allocation method, rebalancing step)

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

/-- The rebalancing step of a pre-allocation method is well defined: for every payment
profile `π` and every `α ≥ 0` there is a budget profile of total `α B` maximizing the minimum
endowment. -/
theorem exists_rebalanced {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π : Fin n → ℝ) :
    ∃ b, IsRebalanced I α π b := by sorry

end MixedPB
