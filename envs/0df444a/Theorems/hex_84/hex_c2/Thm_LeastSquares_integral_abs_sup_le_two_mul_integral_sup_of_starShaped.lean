-- Prove2me | Theorems.hex_84.hex_c2.Thm_LeastSquares_integral_abs_sup_le_two_mul_integral_sup_of_starShaped
-- name    : LeastSquares.integral_abs_sup_le_two_mul_integral_sup_of_starShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:55.873786+00:00
-- url     : https://prove2.me/theorems/84c2eecf-b0b4-591c-bce0-6b58234c76ef
-- title:
--   Least Squares: integral abs sup le two mul integral sup of star Shaped
-- statement:
--   For star-shaped H, E[sup |Z_g|] ≤ 2 E[sup Z_g] under Gaussian measure.
--
--   Uses Gaussian symmetry: E[sup(-Z_g)] = E[sup Z_g] since w and -w have the same distribution.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L704-L821
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L704-L821

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.integral_abs_sup_le_two_mul_integral_sup_of_starShaped (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H)
    (hint_pos : Integrable (fun w => ⨆ g ∈ H, empiricalProcess n x g w) (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ H, -empiricalProcess n x g w) (stdGaussianPi n)) :
    ∫ w, ⨆ g ∈ H, |empiricalProcess n x g w| ∂(stdGaussianPi n) ≤
    2 * ∫ w, ⨆ g ∈ H, empiricalProcess n x g w ∂(stdGaussianPi n) := by sorry
