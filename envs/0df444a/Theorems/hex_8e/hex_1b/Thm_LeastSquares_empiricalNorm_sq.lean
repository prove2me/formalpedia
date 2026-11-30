-- Prove2me | Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq
-- name    : LeastSquares.empiricalNorm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:52.324141+00:00
-- url     : https://prove2.me/theorems/8e1bc9bd-dc12-59e0-9457-54cfdbed5110
-- title:
--   Least Squares: empirical Norm sq
-- statement:
--   The squared empirical norm equals n⁻¹ Σᵢ fᵢ²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L45-L51
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L45-L51

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalNorm_sq (n : ℕ) (f : Fin n → ℝ) :
    (empiricalNorm n f) ^ 2 = (n : ℝ)⁻¹ * ∑ k : Fin n, f k ^ 2 := by sorry
