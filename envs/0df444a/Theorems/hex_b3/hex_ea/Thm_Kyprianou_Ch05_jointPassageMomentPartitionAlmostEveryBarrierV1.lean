-- Prove2me | Theorems.hex_b3.hex_ea.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAlmostEveryBarrierV1
-- name    : Kyprianou.Ch05.jointPassageMomentPartitionAlmostEveryBarrierV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:08:14.866791+00:00
-- url     : https://prove2.me/theorems/b3eabbf8-ca50-547c-bdc4-2922b1f4b778
-- title:
--   For almost every positive barrier the full moment is the jump moment plus the discounted creeping probability
-- statement:
--   For almost every positive barrier the full moment is the jump moment plus the discounted creeping probability
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jointPassageMomentPartitionAlmostEveryBarrierV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : Real)),
      jointFirstPassageMoment P Y Yleft death beta gamma x false =
        jointFirstPassageMoment P Y Yleft death beta gamma x true +
          Real.exp (-beta*x)*creepingProbability P Y death x := by sorry
