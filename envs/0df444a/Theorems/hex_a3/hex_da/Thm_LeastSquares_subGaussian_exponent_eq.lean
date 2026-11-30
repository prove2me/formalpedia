-- Prove2me | Theorems.hex_a3.hex_da.Thm_LeastSquares_subGaussian_exponent_eq
-- name    : LeastSquares.subGaussian_exponent_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:50.389082+00:00
-- url     : https://prove2.me/theorems/a3da9ed1-8adc-5539-9324-41371208094b
-- title:
--   Least Squares: sub Gaussian exponent eq
-- statement:
--   Key rewriting: ‖d‖_n²/(2n) = τ² ‖d‖_n² / 2 where τ = 1/√n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L165-L172
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L165-L172

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.subGaussian_exponent_eq (n : ℕ) (hn : 0 < n) (d : ℝ) :
    d^2 / (2 * n) = (subGaussianParam n)^2 * d^2 / 2 := by sorry
