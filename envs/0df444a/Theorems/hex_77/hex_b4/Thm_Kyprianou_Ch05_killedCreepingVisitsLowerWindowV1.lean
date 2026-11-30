-- Prove2me | Theorems.hex_77.hex_b4.Thm_Kyprianou_Ch05_killedCreepingVisitsLowerWindowV1
-- name    : Kyprianou.Ch05.killedCreepingVisitsLowerWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:42:01.272605+00:00
-- url     : https://prove2.me/theorems/77b45403-9653-4955-9479-23004aada7d4
-- title:
--   killedCreepingVisitsLowerWindowV1
-- statement:
--   M8 excludes exact jump landing at x. Thus a surviving exact upper hit has left limit x and visits every positive backward window strictly before that hit.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedCreepingVisitsLowerWindowV1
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
    (r x : ℝ) (hr : 0 < r) (hrx : r < x) :
    ∀ᵐ w ∂P, (PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0) →
      ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x := by sorry
