-- Prove2me | Theorems.hex_86.hex_2d.Thm_LeastSquares_empiricalProcess_eq_innerProductProcess
-- name    : LeastSquares.empiricalProcess_eq_innerProductProcess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:19.736244+00:00
-- url     : https://prove2.me/theorems/862d54cd-6b2f-59e7-8763-5677e29db0ab
-- title:
--   Least Squares: empirical Process eq inner Product Process
-- statement:
--   Key: The empirical process Z_g equals the inner product process applied to empiricalMetricImage
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L219-L222
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L219-L222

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

theorem LeastSquares.empiricalProcess_eq_innerProductProcess (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = innerProductProcess n (empiricalMetricImage n x g) w := by sorry
