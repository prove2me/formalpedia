-- Prove2me | Theorems.hex_84.hex_fc.Thm_Kyprianou_Ch05_stablePassageInnerTranslationV1
-- name    : Kyprianou.Ch05.stablePassageInnerTranslationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:54:36.014349+00:00
-- url     : https://prove2.me/theorems/84fc2675-fe8e-45e4-9c81-c2802c1f5dfa
-- title:
--   Translate the inner jump-size integral to overshoot coordinates
-- statement:
--   Translate the inner jump-size integral to overshoot coordinates
-- source:
--   Kyprianou (2006), Exercise 5.6(iii)

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.stablePassageInnerTranslationV1 (g : Real → ENNReal) (hg : Measurable g) (y : Real) (hy : 0 ≤ y)
    (A : Set Real) (hA : MeasurableSet A) (hAs : A ⊆ Ioi 0) :
    (∫⁻ z in Ioi y, (if z-y ∈ A then (1 : ENNReal) else 0)
      ∂((volume.restrict (Ioi 0)).withDensity g)) =
      ∫⁻ u in A, g (u+y) ∂volume := by sorry
