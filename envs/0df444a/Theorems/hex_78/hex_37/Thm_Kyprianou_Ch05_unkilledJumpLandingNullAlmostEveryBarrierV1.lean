-- Prove2me | Theorems.hex_78.hex_37.Thm_Kyprianou_Ch05_unkilledJumpLandingNullAlmostEveryBarrierV1
-- name    : Kyprianou.Ch05.unkilledJumpLandingNullAlmostEveryBarrierV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:07:59.806698+00:00
-- url     : https://prove2.me/theorems/7837ce34-3f10-4b58-870f-10276225a796
-- title:
--   Jump landings at a strict-passage barrier have zero probability at almost every positive barrier
-- statement:
--   Jump landings at a strict-passage barrier have zero probability at almost every positive barrier
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledJumpLandingNullAlmostEveryBarrierV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : Real)),
      P {w : Omega | PassageFinite Y death x w ∧
        passageOvershoot Y death x w = 0 ∧
        0 < passageUndershoot Y Yleft death x w} = 0 := by sorry
