-- Prove2me | Theorems.hex_b8.hex_19.Thm_PvsNP_closed_replay_group_budget
-- name    : PvsNP.closed_replay_group_budget
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:01:29.018984+00:00
-- url     : https://prove2.me/theorems/b819e489-2f5e-43b8-8fdb-213b2e67652a
-- title:
--   Counting closed groups in a packing with two capacities
-- statement:
--   If each closed group uses at least half of one of two capacities, its two normalized charges sum to at least one. After clearing denominators, the count of closed groups times the product of the capacities is bounded by twice the sum of the corresponding cross-multiplied resource loads.
-- source:
--   Original interval-budget argument for iterated one-head replay.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

theorem PvsNP.closed_replay_group_budget {Group : Type*} (closed : Finset Group)
    (bits visits : Group → ℕ) (bitCap visitCap : ℕ)
    (closedLarge : ∀ g ∈ closed, bitCap ≤ 2 * bits g ∨ visitCap ≤ 2 * visits g) :
    closed.card * (bitCap * visitCap) ≤
      2 * (∑ g ∈ closed, bits g) * visitCap +
      2 * (∑ g ∈ closed, visits g) * bitCap := by sorry
