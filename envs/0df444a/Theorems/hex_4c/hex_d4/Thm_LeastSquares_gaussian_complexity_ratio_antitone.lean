-- Prove2me | Theorems.hex_4c.hex_d4.Thm_LeastSquares_gaussian_complexity_ratio_antitone
-- name    : LeastSquares.gaussian_complexity_ratio_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:01.799115+00:00
-- url     : https://prove2.me/theorems/4cd48a6e-a2e0-5c83-90d8-7f0af67e6302
-- title:
--   Least Squares: gaussian complexity ratio antitone
-- statement:
--   For star-shaped H, the function δ ↦ G_n(δ;H)/δ is non-increasing.
--
--   **Proof sketch**: Scaling h ↦ (δ/t)h maps B_n(t) into B_n(δ) and Z scales linearly.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L546-L680
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L546-L680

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

theorem LeastSquares.gaussian_complexity_ratio_antitone (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H) (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by sorry
