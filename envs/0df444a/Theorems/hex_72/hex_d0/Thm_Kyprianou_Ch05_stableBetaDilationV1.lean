-- Prove2me | Theorems.hex_72.hex_d0.Thm_Kyprianou_Ch05_stableBetaDilationV1
-- name    : Kyprianou.Ch05.stableBetaDilationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:27.484789+00:00
-- url     : https://prove2.me/theorems/72d09f7e-32aa-40bb-b3da-43885bfa03fb
-- title:
--   Complementary beta power integral at arbitrary level
-- statement:
--   Complementary beta power integral at arbitrary level
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableBetaDilationV1 (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) :
    (∫⁻ y in Ioo (0 : Real) x, ENNReal.ofReal (y ^ (-alpha) * (x-y) ^ (alpha-1)) ∂volume) =
      ENNReal.ofReal (Real.Gamma (1-alpha) * Real.Gamma alpha) := by sorry
