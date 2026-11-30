-- Prove2me | Theorems.hex_56.hex_54.Thm_LeastSquares_euclideanNorm_integrable_stdGaussianPi
-- name    : LeastSquares.euclideanNorm_integrable_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:36.627594+00:00
-- url     : https://prove2.me/theorems/56541412-f753-50c2-a08c-17866e496e87
-- title:
--   Least Squares: euclidean Norm integrable std Gaussian Pi
-- statement:
--   Euclidean norm of Gaussian vector is integrable (Fernique's theorem consequence).
--   Uses lemmas from GaussianConcentration.lean.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L357-L390
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L357-L390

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

theorem LeastSquares.euclideanNorm_integrable_stdGaussianPi (n : ℕ) :
    Integrable (fun w : Fin n → ℝ => euclideanNorm n w) (stdGaussianPi n) := by sorry
