-- Prove2me | Theorems.hex_a2.hex_1a.Thm_Kyprianou_Ch05_positiveLaplaceJumpIntervalV1
-- name    : Kyprianou.Ch05.positiveLaplaceJumpIntervalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:56:41.226799+00:00
-- url     : https://prove2.me/theorems/a21a7ed7-6db0-5c98-8c82-43658cc3b40f
-- title:
--   positiveLaplaceJumpIntervalV1
-- statement:
--   Integrating a jump crossing indicator over strictly positive levels gives the exponential interval integral, which factorises into the pre-jump discount and the jump exponential deficit.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveLaplaceJumpIntervalV1
    (θ v z : ℝ) (hθ : 0 < θ) (hv : 0 < v) (hz : 0 < z) :
    (∫⁻ x in Ioi (0 : ℝ), (if 0 ≤ v ∧ v ≤ x ∧ x < v+z
      then (1 : ENNReal) else 0) * ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal (Real.exp (-θ*v)) *
        ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) := by sorry
