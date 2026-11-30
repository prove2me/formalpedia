-- Prove2me | Theorems.hex_a9.hex_e0.Thm_Kyprianou_Ch05_jumpKernelWeightedLaplaceV1
-- name    : Kyprianou.Ch05.jumpKernelWeightedLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:22.610041+00:00
-- url     : https://prove2.me/theorems/a9e0b0e4-a8c8-4bcb-ac8c-c96df7b58622
-- title:
--   jumpKernelWeightedLaplaceV1
-- statement:
--   Tonelli integrates the crossing indicator over spatial levels first, then factors the resulting exponential interval integral into the potential and jump transforms.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jumpKernelWeightedLaplaceV1
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ᵐ v ∂U, 0 < v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ x in Ioi (0 : ℝ), jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) *
      ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      (∫⁻ v, ENNReal.ofReal (Real.exp (-θ*v)) ∂U) *
      (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) := by sorry
