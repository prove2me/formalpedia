-- Prove2me | Theorems.hex_63.hex_3a.Thm_Kyprianou_Ch05_nonpassageProbabilityZeroV1
-- name    : Kyprianou.Ch05.nonpassageProbabilityZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:21.716156+00:00
-- url     : https://prove2.me/theorems/633a2421-286b-4f63-a81a-d9d57e41d776
-- title:
--   nonpassageProbabilityZeroV1
-- statement:
--   A nonnegative quantity bounded by a decaying exponential is zero.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.nonpassageProbabilityZeroV1 (p x c : ℝ) (hp : 0 ≤ p) (hc : 0 < c)
    (hbound : ∀ n : ℕ, p ≤ Real.exp (x-(n : ℝ)*c)) : p = 0 := by sorry
