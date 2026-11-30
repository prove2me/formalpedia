-- Prove2me | Theorems.hex_68.hex_bf.Thm_LeastSquares_stdGaussianPi_neg_symm
-- name    : LeastSquares.stdGaussianPi_neg_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:47.223385+00:00
-- url     : https://prove2.me/theorems/68bf4a0b-0dc3-5894-99ad-039e9664a57b
-- title:
--   Least Squares: std Gaussian Pi neg symm
-- statement:
--   Gaussian symmetry: w and -w have the same distribution under stdGaussianPi.
--   This follows from the fact that gaussianReal 0 1 is symmetric under negation
--   (using gaussianReal_map_const_mul with c = -1) and this extends to product measures.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L687-L693
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L687-L693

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

theorem LeastSquares.stdGaussianPi_neg_symm (n : ℕ) :
    (stdGaussianPi n).map (fun w => -w) = stdGaussianPi n := by sorry
