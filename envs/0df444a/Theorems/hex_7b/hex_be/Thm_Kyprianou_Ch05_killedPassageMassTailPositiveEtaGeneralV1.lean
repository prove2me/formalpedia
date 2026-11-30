-- Prove2me | Theorems.hex_7b.hex_be.Thm_Kyprianou_Ch05_killedPassageMassTailPositiveEtaGeneralV1
-- name    : Kyprianou.Ch05.killedPassageMassTailPositiveEtaGeneralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:47:56.598835+00:00
-- url     : https://prove2.me/theorems/7bbeaca6-adb9-4daf-9074-b5a106dcb123
-- title:
--   killedPassageMassTailPositiveEtaGeneralV1
-- statement:
--   The positive-killing tail formula follows from the path clock and the occupation formula for every killed subordinator.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPassageMassTailPositiveEtaGeneralV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (heta : 0 < eta) (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} = ENNReal.ofReal eta * U 0 (Ioi x) := by sorry
