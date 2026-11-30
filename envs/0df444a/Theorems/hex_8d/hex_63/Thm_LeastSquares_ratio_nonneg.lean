-- Prove2me | Theorems.hex_8d.hex_63.Thm_LeastSquares_ratio_nonneg
-- name    : LeastSquares.ratio_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:33.33543+00:00
-- url     : https://prove2.me/theorems/8d631a40-d870-5030-8252-57b91575173d
-- title:
--   Least Squares: ratio nonneg
-- statement:
--   For 0 < δ ≤ t, we have 0 ≤ δ/t
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L60-L61
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L60-L61

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.ratio_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 ≤ δ / t := by sorry
