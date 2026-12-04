-- Prove2me | Theorems.hex_50.hex_3f.Thm_stableMarginalScalingGivesExponentHomogeneityV1
-- name    : stableMarginalScalingGivesExponentHomogeneityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:59:54.194781+00:00
-- url     : https://prove2.me/theorems/503fdedb-e06b-5347-bbbf-465d469458d2
-- title:
--   Stable marginal scaling gives homogeneous Lévy exponent
-- statement:
--   The signed characteristic exponent of a marginally self-similar Lévy process is homogeneous: Ψ(rθ) = r^α Ψ(θ). Compare the same characteristic functions at every time t, after dilating time by r^α, and use uniqueness of the continuous exponential parameter (rather than taking a potentially ambiguous complex logarithm).
-- source:
--   Kyprianou (2006), Exercise 7.4; Doney and Kyprianou (2006), Example 7.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem stableMarginalScalingGivesExponentHomogeneityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (α : ℝ) (hα : 0 < α)
    (hXm : ∀ t, Measurable (X t))
    (Ψ : ℝ → ℂ)
    (hLaw : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (((t:ℝ):ℂ) * Ψ θ))
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α)) * X 1 w ∈ B}) :
    ∀ (r θ : ℝ), 0 < r → Ψ (r*θ) = ((r^α:ℝ):ℂ) * Ψ θ := by sorry
