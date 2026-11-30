-- Prove2me | Theorems.hex_6b.hex_aa.Thm_LeastSquares_innerProductProcess_exp_integrable
-- name    : LeastSquares.innerProductProcess_exp_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:01.363215+00:00
-- url     : https://prove2.me/theorems/6baa377f-ca65-5652-8a75-ac69096366ab
-- title:
--   Least Squares: inner Product Process exp integrable
-- statement:
--   Auxiliary: innerProductProcess exp integrability for MGF bound
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L920-L942
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L920-L942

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

theorem LeastSquares.innerProductProcess_exp_integrable (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (l : ℝ) :
    Integrable (fun w => Real.exp (l * (innerProductProcess n v₁ w - innerProductProcess n v₂ w)))
      (stdGaussianPi n) := by sorry
