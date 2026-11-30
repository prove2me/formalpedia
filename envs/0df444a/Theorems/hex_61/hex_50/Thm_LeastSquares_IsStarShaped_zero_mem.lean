-- Prove2me | Theorems.hex_61.hex_50.Thm_LeastSquares_IsStarShaped_zero_mem
-- name    : LeastSquares.IsStarShaped.zero_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:54.523203+00:00
-- url     : https://prove2.me/theorems/615036af-11da-5214-9b55-a81591265619
-- title:
--   Is Star Shaped: zero mem
-- statement:
--   Zero is in any star-shaped set
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L45-L47
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L45-L47

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.IsStarShaped.zero_mem {H : Set (X → ℝ)} (hH : IsStarShaped H) :
    (0 : X → ℝ) ∈ H := by sorry
