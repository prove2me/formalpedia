-- Prove2me | Theorems.hex_a4.hex_4e.Thm_Kyprianou_Ch05_twoMarkJumpDeficitIntegralV1
-- name    : Kyprianou.Ch05.twoMarkJumpDeficitIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:51:58.36626+00:00
-- url     : https://prove2.me/theorems/a44e3518-d4bc-5f32-ac63-a646f1c3c91f
-- title:
--   The two-mark Levy deficit integral is the difference of Laplace exponents less drift
-- statement:
--   The two-mark Levy deficit integral is the difference of Laplace exponents less drift
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkJumpDeficitIntegralV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (q gamma : Real)
    (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫ z in Ioi (0 : Real), (Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma) ∂Pi) =
      (Phi q-Phi gamma)/(q-gamma)-d := by sorry
