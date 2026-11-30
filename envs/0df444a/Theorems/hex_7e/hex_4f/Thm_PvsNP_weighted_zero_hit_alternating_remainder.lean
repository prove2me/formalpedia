-- Prove2me | Theorems.hex_7e.hex_4f.Thm_PvsNP_weighted_zero_hit_alternating_remainder
-- name    : PvsNP.weighted_zero_hit_alternating_remainder
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:59:36.132797+00:00
-- url     : https://prove2.me/theorems/7e4fa96c-e485-4a4d-b9a7-792570df8189
-- title:
--   Weighted inclusion-exclusion has a signed zero-hit remainder
-- statement:
--   Each finite world has an integer weight and a natural number of hits. The alternating sum of its weighted binomial coefficients through depth d equals the total weight of worlds with zero hits plus (-1)^d times the sum over worlds with positive hits of their weight times the number of d-subsets of one fewer than their hits.
-- source:
--   The exact finite remainder used in Bonferroni estimates for limited independence.

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem PvsNP.weighted_zero_hit_alternating_remainder {World : Type*}
    (worlds : Finset World) (hits : World → ℕ) (weight : World → ℤ) (depth : ℕ) :
    (∑ j ∈ Finset.range (depth + 1), (-1 : ℤ) ^ j *
      ∑ w ∈ worlds, weight w * (hits w).choose j) =
      (∑ w ∈ worlds.filter (fun w => hits w = 0), weight w) + (-1 : ℤ) ^ depth *
        ∑ w ∈ worlds.filter (fun w => hits w ≠ 0), weight w * (hits w - 1).choose depth := by sorry
