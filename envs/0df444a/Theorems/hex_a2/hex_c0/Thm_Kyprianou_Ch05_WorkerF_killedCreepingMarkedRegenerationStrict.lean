-- Prove2me | Theorems.hex_a2.hex_c0.Thm_Kyprianou_Ch05_WorkerF_killedCreepingMarkedRegenerationStrict
-- name    : Kyprianou.Ch05.WorkerF.killedCreepingMarkedRegenerationStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:18:27.183675+00:00
-- url     : https://prove2.me/theorems/a2c030ba-e9f8-4ebb-a352-c92cd24d64b8
-- title:
--   killedCreepingMarkedRegenerationStrict
-- statement:
--   Generalise the verified marked regeneration proof using strict paths and positive unkilled Laplace exponent, which ensure finite underlying passage times independently of jump activity.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedCreepingMarkedRegenerationStrict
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
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w))
    (hPos : eta < Phi 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ s : Omega → NNReal,
      (∀ B : Set ℝ, MeasurableSet B →
        P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P) ∧
      (∀ x : ℝ, r ≤ x → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Iio x →
        P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
          ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P) := by
  sorry
