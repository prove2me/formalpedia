-- Prove2me | Theorems.hex_d8.hex_aa.Thm_LeastSquares_empiricalNorm_sub_le
-- name    : LeastSquares.empiricalNorm_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:59.537539+00:00
-- url     : https://prove2.me/theorems/d8aaf67a-195d-522e-a4b5-9fa3f4893bec
-- title:
--   Least Squares: empirical Norm sub le
-- statement:
--   Triangle inequality: ‖a - b‖ ≤ ‖a‖ + ‖b‖ for empirical norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L122-L140
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L122-L140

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

theorem LeastSquares.empiricalNorm_sub_le (n : ℕ) (a b : Fin n → ℝ) :
    empiricalNorm n (fun i => a i - b i) ≤ empiricalNorm n a + empiricalNorm n b := by sorry
