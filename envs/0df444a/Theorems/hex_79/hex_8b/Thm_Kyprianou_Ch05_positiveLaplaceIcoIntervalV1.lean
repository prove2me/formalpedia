-- Prove2me | Theorems.hex_79.hex_8b.Thm_Kyprianou_Ch05_positiveLaplaceIcoIntervalV1
-- name    : Kyprianou.Ch05.positiveLaplaceIcoIntervalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:45:00.790074+00:00
-- url     : https://prove2.me/theorems/798b17f1-c93a-5d54-b09d-e8cae086f815
-- title:
--   positiveLaplaceIcoIntervalV1
-- statement:
--   Apply the fundamental theorem of calculus to the exponential antiderivative. Lebesgue measure ignores the two endpoints, so the Ico and Ioc integrals agree.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveLaplaceIcoIntervalV1
    (θ a b : ℝ) (hθ : 0 < θ) (hab : a ≤ b) :
    (∫⁻ x in Ico a b, ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal ((Real.exp (-θ*a) - Real.exp (-θ*b))/θ) := by sorry
