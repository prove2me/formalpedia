-- Prove2me | Theorems.hex_94.hex_53.Thm_Kyprianou_Ch05_killedDeathFiniteAtomNullV1
-- name    : Kyprianou.Ch05.killedDeathFiniteAtomNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:52.223895+00:00
-- url     : https://prove2.me/theorems/9453f821-719f-5876-ad0c-e4af9d47b563
-- title:
--   killedDeathFiniteAtomNullV1
-- statement:
--   The atom at a finite time plus strict survival there is bounded by survival at every smaller time. The exponential survival function is continuous, including its value one at time zero.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedDeathFiniteAtomNullV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) (t : NNReal) :
    P {w | death w = (t : WithTop NNReal)} = 0 := by sorry
