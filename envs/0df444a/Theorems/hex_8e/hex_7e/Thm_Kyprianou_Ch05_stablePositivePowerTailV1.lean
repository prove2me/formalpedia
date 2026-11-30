-- Prove2me | Theorems.hex_8e.hex_7e.Thm_Kyprianou_Ch05_stablePositivePowerTailV1
-- name    : Kyprianou.Ch05.stablePositivePowerTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:04:10.266817+00:00
-- url     : https://prove2.me/theorems/8e7e0307-16b0-4b01-b328-cfa8515bde95
-- title:
--   Integrate the shifted stable Levy power tail
-- statement:
--   Integrate the shifted stable Levy power tail
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePositivePowerTailV1 (alpha y : Real) (ha : 0 < alpha) (hy : 0 < y) :
    (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal ((y+u) ^ (-1-alpha)) ∂volume) =
      ENNReal.ofReal (y ^ (-alpha) / alpha) := by sorry
