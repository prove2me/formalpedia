-- Prove2me | Theorems.hex_5c.hex_41.Thm_LipschitzConcentration_integral_centeredLipschitz_eq_zero
-- name    : LipschitzConcentration.integral_centeredLipschitz_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:54.375994+00:00
-- url     : https://prove2.me/theorems/5c419560-82f8-59ce-82be-67cf8256d9e1
-- title:
--   Lipschitz Concentration: integral centered Lipschitz eq zero
-- statement:
--   Centered function has mean zero
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L108-L115
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L108-L115

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.integral_centeredLipschitz_eq_zero (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    ∫ w, centeredLipschitz f w ∂(GaussianMeasure.stdGaussianPi n) = 0 := by sorry
