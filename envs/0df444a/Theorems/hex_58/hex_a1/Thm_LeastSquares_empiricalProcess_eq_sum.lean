-- Prove2me | Theorems.hex_58.hex_a1.Thm_LeastSquares_empiricalProcess_eq_sum
-- name    : LeastSquares.empiricalProcess_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:56.118315+00:00
-- url     : https://prove2.me/theorems/58a13f02-cbbb-5dee-b8e7-ae0a1552cd28
-- title:
--   Least Squares: empirical Process eq sum
-- statement:
--   Alternative form: empiricalProcess as sum with coefficients
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L38-L44
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L38-L44

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_eq_sum (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = ∑ i, (n : ℝ)⁻¹ * g (x i) * w i := by sorry
