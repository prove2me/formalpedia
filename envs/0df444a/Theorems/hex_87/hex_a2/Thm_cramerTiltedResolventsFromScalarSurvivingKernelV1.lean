-- Prove2me | Theorems.hex_87.hex_a2.Thm_cramerTiltedResolventsFromScalarSurvivingKernelV1
-- name    : cramerTiltedResolventsFromScalarSurvivingKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:40:39.127733+00:00
-- url     : https://prove2.me/theorems/87a20645-a159-571c-866c-4240969a9bac
-- title:
--   Cramér tilt of the scalar surviving ladder resolvents
-- statement:
--   Mix the tilted survival kernels over local time, with unit exponential discount for the probability law and no discount for the potential. Tonelli and the exponential integral give their Laplace transforms.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem cramerTiltedResolventsFromScalarSurvivingKernelV1
    (K : ℝ → Measure ℝ) (hK : Measurable K)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ t in Ici (0:ℝ), K t B ∂volume)
    (ν : ℝ) (κ : ℝ → ℝ) (hRoot : κ (-ν) = 0)
    (hκ : ∀ h : ℝ, 0 < h → 0 < κ (-ν+h))
    (hSupp : ∀ t : ℝ, 0 ≤ t → K t (Iio 0) = 0)
    (hL : ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, -ν ≤ θ →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
        ENNReal.ofReal (Real.exp (-t*κ θ))) :
    ∃ A : Measure ℝ, IsProbabilityMeasure A ∧ A (Iio 0) = 0 ∧
      ∀ h : ℝ, 0 < h →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y)) ∂A) = (ENNReal.ofReal (1 + κ (-ν+h)))⁻¹ ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y))
          ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y))))) =
          (ENNReal.ofReal (κ (-ν+h)))⁻¹ := by sorry
