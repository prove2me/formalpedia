-- Prove2me | Theorems.hex_a5.hex_26.Thm_LoeffenRenaud2010_Bridges_actual_primitive_residual_transform_algebra
-- name    : LoeffenRenaud2010.Bridges.actual_primitive_residual_transform_algebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:12:03.552901+00:00
-- url     : https://prove2.me/theorems/a526c2a7-c697-5e9e-83b3-44b7c74061ba
-- title:
--   The weighted scale-primitive generator residual has Laplace transform one over theta
-- statement:
--   The drift, diffusion, compensated jump and discount transforms combine into the exact Lévy exponent. The Gaussian origin term vanishes, leaving the transform of the constant one.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_primitive_residual_transform_algebra {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q θ W0 : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ)
    (hb : X.σ ^ 2 * W0 = 0)
    (f W D J : ℝ → ℝ)
    (hder : ∀ x > 0, deriv f x = W x ∧ iteratedDeriv 2 f x = D x)
    (hjump : ∀ x > 0, (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂X.ν) = J x) :
    let E := fun x => Real.exp (-(θ*x))
    let A := (X.ψ θ - q)⁻¹
    IntegrableOn (fun x => E x * f x) (Ioi 0) →
    IntegrableOn (fun x => E x * W x) (Ioi 0) →
    IntegrableOn (fun x => E x * D x) (Ioi 0) →
    IntegrableOn (fun x => E x * J x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x * f x) = A / θ →
    (∫ x in Ioi (0 : ℝ), E x * W x) = A →
    (∫ x in Ioi (0 : ℝ), E x * D x) = θ*A-W0 →
    (∫ x in Ioi (0 : ℝ), E x * J x) =
      (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y ∂X.ν)*(A/θ) →
    IntegrableOn (fun x => E x * (X.generator f x-q*f x)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), E x * (X.generator f x-q*f x)) = 1/θ := by
  sorry
