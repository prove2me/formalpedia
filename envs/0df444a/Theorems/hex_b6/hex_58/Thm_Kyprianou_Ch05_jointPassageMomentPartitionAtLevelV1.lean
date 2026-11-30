-- Prove2me | Theorems.hex_b6.hex_58.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAtLevelV1
-- name    : Kyprianou.Ch05.jointPassageMomentPartitionAtLevelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:08:50.230281+00:00
-- url     : https://prove2.me/theorems/b6581336-3e64-4316-859e-c73165bc8732
-- title:
--   The full marked passage moment splits into positive overshoot and zero-overshoot contributions
-- statement:
--   The full marked passage moment splits into positive overshoot and zero-overshoot contributions
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jointPassageMomentPartitionAtLevelV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hmark : ∀ᵐ w ∂P, passageOvershoot Y death x w = 0 →
      beta * Yleft (passageFiniteTime Y death x w) w = beta*x) :
    jointFirstPassageMoment P Y Yleft death beta gamma x false =
      jointFirstPassageMoment P Y Yleft death beta gamma x true +
        Real.exp (-beta*x)*creepingProbability P Y death x := by sorry
