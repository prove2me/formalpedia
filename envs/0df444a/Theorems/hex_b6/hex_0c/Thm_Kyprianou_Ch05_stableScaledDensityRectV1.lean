-- Prove2me | Theorems.hex_b6.hex_0c.Thm_Kyprianou_Ch05_stableScaledDensityRectV1
-- name    : Kyprianou.Ch05.stableScaledDensityRectV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:25:24.533848+00:00
-- url     : https://prove2.me/theorems/b60c639e-68c4-5f8d-a641-3a4db5cd098e
-- title:
--   Scale invariance of stable density integrals over rectangles
-- statement:
--   Scale invariance of stable density integrals over rectangles
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableScaledDensityRectV1 (alpha x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAp : A ⊆ Ioi 0)
    (hBp : B ⊆ Ioc 0 1) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A, ∫⁻ y in (fun y : Real => y/x) ⁻¹' B,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha))) =
    ∫⁻ u in A, ∫⁻ y in B,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by sorry
