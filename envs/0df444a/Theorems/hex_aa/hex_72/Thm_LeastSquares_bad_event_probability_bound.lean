-- Prove2me | Theorems.hex_aa.hex_72.Thm_LeastSquares_bad_event_probability_bound
-- name    : LeastSquares.bad_event_probability_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:27.355387+00:00
-- url     : https://prove2.me/theorems/aa725936-4d18-509a-b9a2-f4c16ea35e85
-- title:
--   Least Squares: bad event probability bound
-- statement:
--   For u ≥ δ*, P(A(u)) ≤ exp(-nu²/(2σ²)).
--
--   **Proof**:
--   1. Reduce to P(Z(u) ≥ 2u²)
--   2. Use E[Z(u)] ≤ uδ* ≤ u² to get P(Z(u) - E[Z(u)] ≥ u²)
--   3. Apply Gaussian Lipschitz concentration with L = σu/√n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L640-L849
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L640-L849

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.bad_event_probability_bound (hn : 0 < n) {σ δ_star u : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ_star) (hu : 0 < u) (hδu : δ_star ≤ u)
    (H : Set (X → ℝ)) (hH : IsStarShaped H) (x : Fin n → X)
    (hCI : satisfiesCriticalInequality n σ δ_star H x)
    -- Technical hypotheses
    (hne : (empiricalSphere n H u x).Nonempty)
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall H u x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ_star x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    (stdGaussianPi n (badEvent n σ H u x)).toReal ≤ exp (-n * u^2 / (2 * σ^2)) := by sorry
