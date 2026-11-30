-- Prove2me | Theorems.hex_c5.hex_ef.Thm_LeastSquares_localGaussianComplexity_integrand_integrable
-- name    : LeastSquares.localGaussianComplexity_integrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:46.198186+00:00
-- url     : https://prove2.me/theorems/c5ef0e0b-9e85-5d80-bdf3-f3df62fce83a
-- title:
--   Least Squares: local Gaussian Complexity integrand integrable
-- statement:
--   Helper: The supremum of |Z_g| over a localized ball is integrable under stdGaussianPi.
--
--   This follows from Cauchy-Schwarz: sup_{g ∈ B_n(δ)} |Z w g| ≤ δ * ‖w‖ / √n,
--   and the Gaussian norm is integrable by Fernique's theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L478-L541
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L478-L541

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

theorem LeastSquares.localGaussianComplexity_integrand_integrable (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X) :
    Integrable (fun w => ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) (stdGaussianPi n) := by sorry
