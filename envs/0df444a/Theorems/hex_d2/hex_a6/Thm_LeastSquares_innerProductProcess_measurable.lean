-- Prove2me | Theorems.hex_d2.hex_a6.Thm_LeastSquares_innerProductProcess_measurable
-- name    : LeastSquares.innerProductProcess_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:01.409134+00:00
-- url     : https://prove2.me/theorems/d2a617c7-fee5-5328-bdd4-b06920bdf014
-- title:
--   Least Squares: inner Product Process measurable
-- statement:
--   Auxiliary: innerProductProcess is measurable
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L945-L953
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L945-L953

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

theorem LeastSquares.innerProductProcess_measurable (n : ℕ) (v : EmpiricalSpace n) :
    Measurable (fun w => innerProductProcess n v w) := by sorry
