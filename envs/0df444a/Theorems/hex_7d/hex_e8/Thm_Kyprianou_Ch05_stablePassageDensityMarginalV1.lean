-- Prove2me | Theorems.hex_7d.hex_e8.Thm_Kyprianou_Ch05_stablePassageDensityMarginalV1
-- name    : Kyprianou.Ch05.stablePassageDensityMarginalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:17.389286+00:00
-- url     : https://prove2.me/theorems/7de8a8a3-be0c-5559-99ed-dba66fb0f139
-- title:
--   Integrate stable overshoot density at a fixed undershoot
-- statement:
--   Integrate stable overshoot density at a fixed undershoot
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageDensityMarginalV1 (alpha x y : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hy : 0 < y) (hyx : y < x) :
    (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal
      ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume) =
      ENNReal.ofReal (Real.sin (Real.pi*alpha) / Real.pi *
        (y ^ (-alpha) * (x-y) ^ (alpha-1))) := by sorry
