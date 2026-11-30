-- Prove2me | Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
-- name    : LeastSquares.empiricalNorm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:43.836912+00:00
-- url     : https://prove2.me/theorems/b2be7106-916f-5114-ad80-51282fdabf49
-- title:
--   Least Squares: empirical Norm nonneg
-- statement:
--   Empirical norm is non-negative
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L54-L55
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L54-L55

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalNorm_nonneg (n : ℕ) (f : Fin n → ℝ) : 0 ≤ empiricalNorm n f := by sorry
