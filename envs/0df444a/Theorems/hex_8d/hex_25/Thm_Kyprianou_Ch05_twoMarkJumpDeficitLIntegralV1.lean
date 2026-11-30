-- Prove2me | Theorems.hex_8d.hex_25.Thm_Kyprianou_Ch05_twoMarkJumpDeficitLIntegralV1
-- name    : Kyprianou.Ch05.twoMarkJumpDeficitLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:25.576036+00:00
-- url     : https://prove2.me/theorems/8d250665-a68a-47ac-b9d0-ba4b295b554e
-- title:
--   The nonnegative Levy deficit transform has the stated real value
-- statement:
--   The nonnegative Levy deficit transform has the stated real value
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkJumpDeficitLIntegralV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (q gamma : Real)
    (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi).toReal =
      (Phi q-Phi gamma)/(q-gamma)-d := by sorry
