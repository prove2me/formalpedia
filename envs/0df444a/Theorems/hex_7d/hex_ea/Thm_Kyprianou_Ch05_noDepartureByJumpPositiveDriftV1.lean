-- Prove2me | Theorems.hex_7d.hex_ea.Thm_Kyprianou_Ch05_noDepartureByJumpPositiveDriftV1
-- name    : Kyprianou.Ch05.noDepartureByJumpPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:35:03.664438+00:00
-- url     : https://prove2.me/theorems/7deab324-e5ac-5bad-83cd-217187cab285
-- title:
--   No departure by a jump from a fixed level with positive drift
-- statement:
--   A positive-drift subordinator has zero probability of a positive first-passage overshoot with zero undershoot at a fixed positive level.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.noDepartureByJumpPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d) (x : ℝ) (hx : 0 < x) :
    P {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w = 0} = 0 := by sorry
