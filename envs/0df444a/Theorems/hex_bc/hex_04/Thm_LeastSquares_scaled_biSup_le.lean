-- Prove2me | Theorems.hex_bc.hex_04.Thm_LeastSquares_scaled_biSup_le
-- name    : LeastSquares.scaled_biSup_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:09.16607+00:00
-- url     : https://prove2.me/theorems/bc04e0d2-782f-5b8d-83d7-9d3af220d73e
-- title:
--   Least Squares: scaled bi Sup le
-- statement:
--   Scaled supremum bound (pointwise in w).
--
--   For any w, the scaled supremum over B_n(t;H) is bounded by the supremum over B_n(δ;H).
--
--   Key idea: For each h ∈ B_n(t;H), the scaled function g = (δ/t)•h ∈ B_n(δ;H),
--   and (δ/t) * |process(h)| = |process(g)| ≤ sup over B_n(δ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L185-L320
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L185-L320

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.scaled_biSup_le {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {w : Fin n → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hbdd : BddAbove {y | ∃ h ∈ localizedBall H t x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    (δ / t) * (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) ≤
    ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by sorry
