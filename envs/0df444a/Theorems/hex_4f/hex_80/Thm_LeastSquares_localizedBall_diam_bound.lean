-- Prove2me | Theorems.hex_4f.hex_80.Thm_LeastSquares_localizedBall_diam_bound
-- name    : LeastSquares.localizedBall_diam_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:16.521731+00:00
-- url     : https://prove2.me/theorems/4f80fbd4-f7c7-5b57-8ef3-4ac92a9a6846
-- title:
--   Least Squares: localized Ball diam bound
-- statement:
--   **Lemma 5.1**: The diameter of a localized ball B_n(δ; H) is at most 2δ.
--
--   For g₁, g₂ ∈ B_n(δ), we have:
--   ‖g₁ - g₂‖_n ≤ ‖g₁‖_n + ‖g₂‖_n ≤ δ + δ = 2δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L162-L175
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L162-L175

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

theorem LeastSquares.localizedBall_diam_bound (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (hg₁ : g₁ ∈ localizedBall H δ x) (hg₂ : g₂ ∈ localizedBall H δ x) :
    empiricalDist n x g₁ g₂ ≤ 2 * δ := by sorry
