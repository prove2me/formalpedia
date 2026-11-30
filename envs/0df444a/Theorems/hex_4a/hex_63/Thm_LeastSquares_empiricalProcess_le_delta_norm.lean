-- Prove2me | Theorems.hex_4a.hex_63.Thm_LeastSquares_empiricalProcess_le_delta_norm
-- name    : LeastSquares.empiricalProcess_le_delta_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:38.277806+00:00
-- url     : https://prove2.me/theorems/4a63cab3-0027-5c8f-a5c5-eb0576371c45
-- title:
--   Least Squares: empirical Process le delta norm
-- statement:
--   Empirical process is bounded by δ times normalized w norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L415-L472
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L415-L472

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

theorem LeastSquares.empiricalProcess_le_delta_norm (n : ℕ) (hn : 0 < n) (x : Fin n → X) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (g : X → ℝ) (hg : g ∈ localizedBall H δ x) (w : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| ≤ δ / Real.sqrt n * euclideanNorm n w := by sorry
