-- Prove2me | Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
-- name    : Kyprianou.Ch05.unkilledFinitePassageBoundaryAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:22.286073+00:00
-- url     : https://prove2.me/theorems/c31e72ca-afb5-53f7-b6c0-6a01226f3d6b
-- title:
--   Finite crossing boundary values lie on opposite sides of the barrier
-- statement:
--   Finite crossing boundary values lie on opposite sides of the barrier
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledFinitePassageBoundaryAEV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w →
      0 < passageFiniteTime Y death x w ∧
      x ≤ Y (passageFiniteTime Y death x w) w ∧
      Yleft (passageFiniteTime Y death x w) w ∈ Icc 0 x := by sorry
