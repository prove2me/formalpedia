-- Prove2me | Theorems.hex_60.hex_2a.Thm_Kyprianou_Ch05_killedPotentialPositiveHalflineNonzeroPositiveDriftV1
-- name    : Kyprianou.Ch05.killedPotentialPositiveHalflineNonzeroPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:45.858072+00:00
-- url     : https://prove2.me/theorems/602ac018-3cb9-586a-9fb9-9098eabbe52e
-- title:
--   killedPotentialPositiveHalflineNonzeroPositiveDriftV1
-- statement:
--   Strictly increasing paths have positive values at positive times. The survival bound on a unit time interval shows the positive potential is nonzero.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPotentialPositiveHalflineNonzeroPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) ≠ 0 := by sorry
