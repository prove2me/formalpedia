-- Prove2me | Theorems.hex_70.hex_1e.Thm_Kyprianou_Ch05_creepingPassagePartitionV1
-- name    : Kyprianou.Ch05.creepingPassagePartitionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:01:38.564384+00:00
-- url     : https://prove2.me/theorems/701e05a8-f2b6-5602-9193-d0123ffd8c1f
-- title:
--   creepingPassagePartitionV1
-- statement:
--   Partition finite passage by exact landing and positive overshoot, using measurable subsets of the null-measurable events.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingPassagePartitionV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (creepingProbability P Y death x) +
      jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) =
        P {w | PassageFinite Y death x w} := by sorry
