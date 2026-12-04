-- Prove2me | Theorems.hex_bf.hex_89.Thm_ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
-- name    : ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:28:56.911373+00:00
-- url     : https://prove2.me/theorems/bf8933da-dbe4-5fc5-b3cd-353344e9ba06
-- title:
--   A ratio Laplace law identifies the normalized discounted bivariate potential
-- statement:
--   If a potential has the reciprocal joint Laplace exponent and a finite nonnegative time-height law has the corresponding ratio transform at a fixed positive discount, the law equals the potential tilted by the exponential of negative discounted time and multiplied by the exponent at that discount and zero height argument.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
    (mu U : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (p : ℝ) (hp : 0 < p)
    (kappa : ℝ → ℝ → ℝ) (hk : 0 < kappa p 0)
    (hU : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa a b))⁻¹)
    (hRatio : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
        ENNReal.ofReal (kappa p 0) * (ENNReal.ofReal (kappa (p+a) b))⁻¹) :
    mu = ENNReal.ofReal (kappa p 0) •
      U.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1))) := by sorry
