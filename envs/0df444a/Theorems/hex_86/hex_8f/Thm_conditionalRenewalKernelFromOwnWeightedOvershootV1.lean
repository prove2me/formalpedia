-- Prove2me | Theorems.hex_86.hex_8f.Thm_conditionalRenewalKernelFromOwnWeightedOvershootV1
-- name    : conditionalRenewalKernelFromOwnWeightedOvershootV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T18:24:49.49624+00:00
-- url     : https://prove2.me/theorems/868feefd-2e21-5f77-b62a-a21ea18175ee
-- title:
--   Positive overshoot renewal kernel from weighted stopped tests
-- statement:
--   A nonnegative stopped overshoot whose positive Laplace tests equal the ascending strict-passage transform has the ascending-height renewal kernel, including when the scalar model is unkilled.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.8

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem conditionalRenewalKernelFromOwnWeightedOvershootV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (f : Ω → ℝ) (hm : AEMeasurable f P)
    (hn : ∀ᵐ w ∂P.restrict A, 0 ≤ f w)
    (eta d : ℝ) (ν U : Measure ℝ) (φ : ℝ → ℝ) (hT : IsKilledLaplaceTriplet eta d ν φ)
    (hp : 0 < φ 1) (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (φ b))⁻¹)
    (x : ℝ) (hx : 0 < x)
    (hOrg : ∀ b : ℝ, 0 < b → (∫ w in A, Real.exp (-b*f w) ∂P) =
      φ b * (∫ h in Ioi x, Real.exp (-b*(h-x)) ∂U)) :
    ∀ y : ℝ, 0 < y → P {w | w ∈ A ∧ y < f w} =
      ∫⁻ h in Icc 0 x, ν (Ioi (y+x-h)) ∂U := by sorry
