-- Prove2me | Theorems.hex_5f.hex_b3.Thm_rogozinOneSidedCDFForcesPhiNonnegV1
-- name    : rogozinOneSidedCDFForcesPhiNonnegV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:13:44.417549+00:00
-- url     : https://prove2.me/theorems/5fb33db6-296f-5ffa-bbfb-5f7f1b1392e2
-- title:
--   Nonnegativity of the one-sided overshoot kernel
-- statement:
--   If the one-sided passage formula holds at all starting points at or below the boundary, the formula for the cumulative overshoot function is nonnegative at every argument.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false

theorem rogozinOneSidedCDFForcesPhiNonnegV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (p : ℝ)
    (hOne : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
       P {w | let tau := firstUpOfOne X x w
         tau ≠ ⊤ ∧ x + X (tau.untopD 0) w ≤ 1 + y} =
           if x = 1 then 1 else ENNReal.ofReal (rogozinPhi p (y / (1 - x)))) :
    ∀ y : ℝ, 0 ≤ rogozinPhi p y := by sorry
