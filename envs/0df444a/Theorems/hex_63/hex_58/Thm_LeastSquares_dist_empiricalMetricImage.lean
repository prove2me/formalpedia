-- Prove2me | Theorems.hex_63.hex_58.Thm_LeastSquares_dist_empiricalMetricImage
-- name    : LeastSquares.dist_empiricalMetricImage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:05.360711+00:00
-- url     : https://prove2.me/theorems/6358c432-accc-549f-8bc3-22df274f70be
-- title:
--   Least Squares: dist empirical Metric Image
-- statement:
--   The distance between empiricalMetricImages equals the empirical norm of pointwise differences
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L195-L198
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L195-L198

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.dist_empiricalMetricImage {X : Type*} (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    dist (empiricalMetricImage n x g₁) (empiricalMetricImage n x g₂) =
    empiricalNorm n (fun i => g₁ (x i) - g₂ (x i)) := by sorry
