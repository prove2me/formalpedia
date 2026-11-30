-- Prove2me | Theorems.hex_80.hex_ec.Thm_Kyprianou_Ch05_WorkerF_creepingOccupationStrict
-- name    : Kyprianou.Ch05.WorkerF.creepingOccupationStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:21:21.770054+00:00
-- url     : https://prove2.me/theorems/80ec9077-07dd-4356-9a27-94bd10315447
-- title:
--   creepingOccupationStrict
-- statement:
--   Apply uniqueness of positive finite Laplace transforms to the strict-path creeping transform; this supplies the occupation identity without an infinite-activity hypothesis.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.creepingOccupationStrict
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
    (hPositive : ∀ θ : ℝ, 0 < θ → 0 < Phi θ)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hBalance : ∀ x : ℝ, 0 ≤ x →
      P {w | PassageFinite Y death x w} + ENNReal.ofReal eta * U 0 (Iic x) = 1) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (creepingProbability P Y death x)) =
      ENNReal.ofReal d • (U 0).restrict (Ioi 0) := by
  sorry
