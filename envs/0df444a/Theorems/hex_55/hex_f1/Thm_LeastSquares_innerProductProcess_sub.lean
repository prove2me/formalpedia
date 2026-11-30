-- Prove2me | Theorems.hex_55.hex_f1.Thm_LeastSquares_innerProductProcess_sub
-- name    : LeastSquares.innerProductProcess_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:44.745566+00:00
-- url     : https://prove2.me/theorems/55f11fb6-eadb-5908-8637-2da87f4acdb4
-- title:
--   Least Squares: inner Product Process sub
-- statement:
--   Inner product process is linear in v
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L205-L216
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L205-L216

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

theorem LeastSquares.innerProductProcess_sub (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (w : Fin n → ℝ) :
    innerProductProcess n v₁ w - innerProductProcess n v₂ w =
    innerProductProcess n (v₁ - v₂) w := by sorry
