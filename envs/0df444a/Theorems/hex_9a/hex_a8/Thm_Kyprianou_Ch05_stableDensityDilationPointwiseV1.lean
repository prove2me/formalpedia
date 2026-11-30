-- Prove2me | Theorems.hex_9a.hex_a8.Thm_Kyprianou_Ch05_stableDensityDilationPointwiseV1
-- name    : Kyprianou.Ch05.stableDensityDilationPointwiseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:23:41.493661+00:00
-- url     : https://prove2.me/theorems/9aa83aed-b6b8-4b61-a50e-4291c8610093
-- title:
--   Stable joint density transforms under positive dilation
-- statement:
--   Stable joint density transforms under positive dilation
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableDensityDilationPointwiseV1 (alpha x u y : Real) (hx : 0 < x) (hu : 0 < u)
    (hy : 0 < y) (hy1 : y < 1) :
    ENNReal.ofReal (x^2) * ENNReal.ofReal
      ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-x*y) ^ (alpha-1) * (x*y+x*u) ^ (-1-alpha)) =
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by sorry
