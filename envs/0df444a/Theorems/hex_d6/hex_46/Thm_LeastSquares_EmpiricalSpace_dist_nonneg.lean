-- Prove2me | Theorems.hex_d6.hex_46.Thm_LeastSquares_EmpiricalSpace_dist_nonneg
-- name    : LeastSquares.EmpiricalSpace.dist_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:05.150015+00:00
-- url     : https://prove2.me/theorems/d6467cc3-a39d-5608-bbe8-0081ca257e7d
-- title:
--   Empirical Space: dist nonneg
-- statement:
--   dist(a, b) ≥ 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L115-L116
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L115-L116

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace

theorem LeastSquares.EmpiricalSpace.dist_nonneg (n : ℕ) (a b : EmpiricalSpace n) : 0 ≤ dist a b := by sorry
