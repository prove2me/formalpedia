-- Prove2me | Theorems.hex_c4.hex_a4.Thm_boundedPositiveJumpIntensityLaplaceLawV1
-- name    : boundedPositiveJumpIntensityLaplaceLawV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T13:29:57.98081+00:00
-- url     : https://prove2.me/theorems/c4a4c48e-fd8f-5bfe-8a1d-cf093b962f1a
-- title:
--   Small-jump law with exact Laplace transform and finite exponential moment
-- statement:
--   A measure supported on the positive unit interval with integrable jump size gives a nonnegative probability law with the uncompensated Laplace exponent and a finite exponential moment.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology
set_option autoImplicit false


open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology

theorem boundedPositiveJumpIntensityLaplaceLawV1
    (nu : Measure Real) (hSupp : ∀ᵐ x ∂nu, x ∈ Ioc (0:Real) 1)
    (hi : Integrable (fun x : Real => x) nu) :
    ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (P : Measure Real)) < ⊤ ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x : Real, (Real.exp (-θ*x)-1) ∂nu)) := by sorry
