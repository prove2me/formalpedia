-- Prove2me | Theorems.hex_4e.hex_18.Thm_Kyprianou_Ch05_creepingBoundedByBackwardWindowV1
-- name    : Kyprianou.Ch05.creepingBoundedByBackwardWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:12:09.450386+00:00
-- url     : https://prove2.me/theorems/4e18f45f-a08b-405e-91da-320f45f0e8c6
-- title:
--   creepingBoundedByBackwardWindowV1
-- statement:
--   Every exact creeping path at a level within a backward window visits that window before death. This yields the probability bound by almost-sure inclusion.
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

theorem Kyprianou.Ch05.creepingBoundedByBackwardWindowV1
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
    (r y x : ℝ) (hr : 0 < r) (hry : r ≤ y) (hyx : y < x) :
    creepingProbability P Y death y ≤
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal := by sorry
