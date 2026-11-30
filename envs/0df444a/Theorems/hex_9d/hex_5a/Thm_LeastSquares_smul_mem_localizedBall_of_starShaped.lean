-- Prove2me | Theorems.hex_9d.hex_5a.Thm_LeastSquares_smul_mem_localizedBall_of_starShaped
-- name    : LeastSquares.smul_mem_localizedBall_of_starShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:30.675173+00:00
-- url     : https://prove2.me/theorems/9d5a08be-eade-505f-9b1e-c0a1b61e5775
-- title:
--   Least Squares: smul mem localized Ball of star Shaped
-- statement:
--   Scaled function stays in localized ball
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L314-L332
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L314-L332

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

theorem LeastSquares.smul_mem_localizedBall_of_starShaped (n : ℕ) (H : Set (X → ℝ)) (δ t : ℝ)
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) (x : Fin n → X) (hH : IsStarShaped H)
    (h : X → ℝ) (hh : h ∈ localizedBall H t x) :
    ((δ / t) • h) ∈ localizedBall H δ x := by sorry
