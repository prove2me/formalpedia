-- Prove2me | Theorems.hex_99.hex_3e.Thm_Kyprianou_Ch05_stablePassageDensityMassV1
-- name    : Kyprianou.Ch05.stablePassageDensityMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:25.45314+00:00
-- url     : https://prove2.me/theorems/993e01cf-53e1-412c-94f1-2f89736b1bea
-- title:
--   The stable joint passage density has total mass one
-- statement:
--   The stable joint passage density has total mass one
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageDensityMassV1 (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) :
    (∫⁻ u in Ioi (0 : Real), ∫⁻ y in Ioc (0 : Real) x,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume ∂volume) = 1 := by sorry
