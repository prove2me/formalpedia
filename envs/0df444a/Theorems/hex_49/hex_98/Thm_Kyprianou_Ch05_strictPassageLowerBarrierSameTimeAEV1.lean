-- Prove2me | Theorems.hex_49.hex_98.Thm_Kyprianou_Ch05_strictPassageLowerBarrierSameTimeAEV1
-- name    : Kyprianou.Ch05.strictPassageLowerBarrierSameTimeAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:00:32.897679+00:00
-- url     : https://prove2.me/theorems/4998a742-a51b-4cf1-965d-96bef9d3ea65
-- title:
--   A lower barrier between prelevel and postlevel has the same finite crossing time
-- statement:
--   A lower barrier between prelevel and postlevel has the same finite crossing time
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.strictPassageLowerBarrierSameTimeAEV1 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x y : Real) (hx : 0 < x) (hy : y < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w →
      Yleft (passageFiniteTime Y death x w) w ≤ y →
      PassageFinite Y death y w ∧
      passageFiniteTime Y death y w = passageFiniteTime Y death x w := by sorry
