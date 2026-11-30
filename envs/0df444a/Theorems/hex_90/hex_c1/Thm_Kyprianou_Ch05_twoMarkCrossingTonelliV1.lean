-- Prove2me | Theorems.hex_90.hex_c1.Thm_Kyprianou_Ch05_twoMarkCrossingTonelliV1
-- name    : Kyprianou.Ch05.twoMarkCrossingTonelliV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:31.964802+00:00
-- url     : https://prove2.me/theorems/90c15f19-5911-47eb-b977-809e50a34897
-- title:
--   Tonelli factorisation for the two marked exponential crossing integral
-- statement:
--   Tonelli factorisation for the two marked exponential crossing integral
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkCrossingTonelliV1 (U Pi : Measure Real) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ᵐ v ∂U, 0 ≤ v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (q beta gamma : Real) (hgq : gamma < q) :
    (∫⁻ x in Ioi (0 : Real), ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
      ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂U) =
      (∫⁻ v, ENNReal.ofReal (Real.exp (-(q+beta)*v)) ∂U) *
        (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi) := by sorry
