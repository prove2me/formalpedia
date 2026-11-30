-- Prove2me | Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
-- name    : Kyprianou.Ch05.killedSubordinatorStrictMonoPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:48:58.646661+00:00
-- url     : https://prove2.me/theorems/50896036-0c1f-400d-8cd5-3c100b8c4fb2
-- title:
--   killedSubordinatorStrictMonoPositiveDriftV1
-- statement:
--   Stationary increments have no zero atom at positive elapsed times. Countably many rational time pairs and monotonicity then imply strict increase of the whole path almost surely.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedSubordinatorStrictMonoPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d) :
    ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w) := by sorry
