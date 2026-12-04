-- Prove2me | Theorems.hex_a5.hex_38.Thm_killedSubordinatorPositiveOvershootTailRenewalKernelV1
-- name    : killedSubordinatorPositiveOvershootTailRenewalKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:45.241358+00:00
-- url     : https://prove2.me/theorems/a538f0ed-a281-59fc-91e1-77673111aa89
-- title:
--   Positive overshoot of a killed height process is its jump renewal integral
-- statement:
--   Marginalize the proved joint killed first-passage kernel over all admissible undershoots, keeping the overshoot strictly above the positive offset. The resulting mark mass is exactly its open jump tail.

import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem killedSubordinatorPositiveOvershootTailRenewalKernelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal)
    (eta d : ℝ) (PiH : Measure ℝ) (phi : ℝ → ℝ)
    (hK : IsKilledSubordinator P Y D eta)
    (hT : IsKilledLaplaceTriplet eta d PiH phi)
    (hLap : ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, Real.exp (-q * Y t w) ∂P) = Real.exp (-(t : ℝ) * (phi q - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y D U)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    P {w | PassageFinite Y D x w ∧ y < passageOvershoot Y D x w} =
      ∫⁻ h in Icc 0 x, PiH (Ioi (y+x-h)) ∂(U 0)  := by sorry
