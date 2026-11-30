-- Prove2me | Theorems.hex_b9.hex_e5.Thm_Kyprianou_Ch05_WorkerF_creepingMarkovSandwichStrict
-- name    : Kyprianou.Ch05.WorkerF.creepingMarkovSandwichStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:18:34.226349+00:00
-- url     : https://prove2.me/theorems/b9e5da4e-b17e-4909-bed5-f05b85cb02a5
-- title:
--   creepingMarkovSandwichStrict
-- statement:
--   Use general marked regeneration and the existing intersection probability identity to obtain both creeping sandwich inequalities for strictly increasing paths.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.creepingMarkovSandwichStrict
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
    (hPos : eta < Phi 1) :
    let p := creepingProbability P Y death
    ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1-p b := by
  sorry
