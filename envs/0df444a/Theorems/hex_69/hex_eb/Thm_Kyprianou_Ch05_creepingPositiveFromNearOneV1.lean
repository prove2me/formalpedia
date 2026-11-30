-- Prove2me | Theorems.hex_69.hex_eb.Thm_Kyprianou_Ch05_creepingPositiveFromNearOneV1
-- name    : Kyprianou.Ch05.creepingPositiveFromNearOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:07:19.824161+00:00
-- url     : https://prove2.me/theorems/69ebde77-166c-48b8-8b2c-8147887bd61d
-- title:
--   creepingPositiveFromNearOneV1
-- statement:
--   Near-origin positivity follows from the limit at zero. Subdivide an arbitrary positive barrier into equal positive steps and use the accepted positive-multiples theorem.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingPositiveFromNearOneV1
    (p : ℝ → ℝ) (hZero : p 0 = 1)
    (hMul : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hLim : Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ∀ x : ℝ, 0 ≤ x → 0 < p x := by sorry
