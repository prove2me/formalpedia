-- Prove2me | Theorems.hex_7f.hex_6c.Thm_LeastSquares_master_error_bound
-- name    : LeastSquares.master_error_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:08:40.036178+00:00
-- url     : https://prove2.me/theorems/7f6c0b43-9d07-5692-a76b-5f5b49f5ad2b
-- title:
--   Least Squares: master error bound
-- statement:
--   For t ≥ δ*, P(‖f̂ - f*‖_n² ≤ 16tδ*) ≥ 1 - exp(-ntδ*/(2σ²)).
--
--   **Proof**:
--   1. Basic inequality: (1/2)‖Δ‖_n² ≤ (σ/n) Σ wᵢΔ(xᵢ)
--   2. On good event A(√(tδ*))ᶜ, the RHS is bounded
--   3. Case split on ‖Δ‖_n vs √(tδ*)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L878-L1037
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L878-L1037

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.master_error_bound (hn : 0 < n)
    (M : RegressionModel n X) (F : Set (X → ℝ))
    (hF_star : M.f_star ∈ F)
    -- δ_star is the critical radius for the shifted class
    (δ_star : ℝ) (hδ : 0 < δ_star)
    (hCI : satisfiesCriticalInequality n M.σ δ_star (shiftedClass F M.f_star) M.x)
    (hH_star : IsStarShaped (shiftedClass F M.f_star))
    -- t ≥ δ_star
    (t : ℝ) (ht : δ_star ≤ t)
    -- Least squares estimator (depends on noise realization w)
    (f_hat : (Fin n → ℝ) → (X → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) F M.x (f_hat w))
    -- Technical hypotheses for the probability bound
    (hne : (empiricalSphere n (shiftedClass F M.f_star) (Real.sqrt (t * δ_star)) M.x).Nonempty)
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass F M.f_star)
        (Real.sqrt (t * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass F M.f_star) δ_star M.x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass F M.f_star)
        (Real.sqrt (t * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|}) :
    (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * t * δ_star}).toReal ≥
      1 - exp (-n * t * δ_star / (2 * M.σ^2)) := by sorry
