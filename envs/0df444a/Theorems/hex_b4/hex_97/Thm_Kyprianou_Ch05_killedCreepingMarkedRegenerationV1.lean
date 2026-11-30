-- Prove2me | Theorems.hex_b4.hex_97.Thm_Kyprianou_Ch05_killedCreepingMarkedRegenerationV1
-- name    : Kyprianou.Ch05.killedCreepingMarkedRegenerationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:58:33.703033+00:00
-- url     : https://prove2.me/theorems/b497b98e-98fc-4035-a377-feed5e69cce6
-- title:
--   killedCreepingMarkedRegenerationV1
-- statement:
--   Exact killed creeping above a marked lower passage regenerates through the residual spatial gap; the same finite underlying passage-time representative computes the lower marked mass.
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

theorem Kyprianou.Ch05.killedCreepingMarkedRegenerationV1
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
    (r : ℝ) (hr : 0 < r) :
    ∃ s : Omega → NNReal,
      (∀ B : Set ℝ, MeasurableSet B →
        P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P) ∧
      (∀ x : ℝ, r ≤ x → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Iio x →
        P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
          ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P) := by sorry
