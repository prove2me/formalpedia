-- Prove2me | Theorems.hex_4d.hex_3b.Thm_LeastSquares_euclidean_norm_sq
-- name    : LeastSquares.euclidean_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:52.799805+00:00
-- url     : https://prove2.me/theorems/4d3bc257-f9ae-5a7e-bbac-14affe503395
-- title:
--   Least Squares: euclidean norm sq
-- statement:
--   Norm on EuclideanSpace in terms of sum of squares
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L92-L98
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L92-L98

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

theorem LeastSquares.euclidean_norm_sq (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖a‖ = Real.sqrt (∑ i : Fin n, (a i)^2) := by sorry
