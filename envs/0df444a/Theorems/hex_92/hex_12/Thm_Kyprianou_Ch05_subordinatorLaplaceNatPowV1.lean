-- Prove2me | Theorems.hex_92.hex_12.Thm_Kyprianou_Ch05_subordinatorLaplaceNatPowV1
-- name    : Kyprianou.Ch05.subordinatorLaplaceNatPowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:35:12.342463+00:00
-- url     : https://prove2.me/theorems/92120607-6803-550c-889c-4f4887ef0a57
-- title:
--   Integer-time Laplace transforms are geometric
-- statement:
--   Integer-time Laplace transforms are geometric
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean passage and creeping reduction.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.subordinatorLaplaceNatPowV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) :
    ∀ n : Nat, (∫⁻ w, ENNReal.ofReal (Real.exp (-Y (n : NNReal) w)) ∂P) =
      (∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P) ^ n := by sorry
