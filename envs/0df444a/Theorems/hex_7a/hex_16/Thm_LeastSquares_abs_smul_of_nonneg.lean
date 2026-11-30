-- Prove2me | Theorems.hex_7a.hex_16.Thm_LeastSquares_abs_smul_of_nonneg
-- name    : LeastSquares.abs_smul_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:05.43561+00:00
-- url     : https://prove2.me/theorems/7a16a055-f981-526d-b3ba-4e317b9c384a
-- title:
--   Least Squares: abs smul of nonneg
-- statement:
--   Absolute value scaling for non-negative
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L142-L144
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L142-L144

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.abs_smul_of_nonneg {α x : ℝ} (hα : 0 ≤ α) :
    |α * x| = α * |x| := by sorry
