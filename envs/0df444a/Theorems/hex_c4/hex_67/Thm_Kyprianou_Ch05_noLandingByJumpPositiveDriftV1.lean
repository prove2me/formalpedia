-- Prove2me | Theorems.hex_c4.hex_67.Thm_Kyprianou_Ch05_noLandingByJumpPositiveDriftV1
-- name    : Kyprianou.Ch05.noLandingByJumpPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:29:53.605216+00:00
-- url     : https://prove2.me/theorems/c467f4cb-2f06-5891-82bd-7fd92ad8fc46
-- title:
--   No exact landing by a jump with positive drift
-- statement:
--   A positive-drift subordinator cannot land exactly on a fixed positive level by a jump at strict first passage, almost surely.
-- source:
--   Kyprianou (2006), Theorem 5.7 and Theorem 5.9

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.noLandingByJumpPositiveDriftV1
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
    (hd : 0 < d) :
    ∀ x : Real, 0 < x →
      P {omega : Omega |
        PassageFinite Y death x omega ∧
        passageOvershoot Y death x omega = 0 ∧
        0 < passageUndershoot Y Yleft death x omega} = 0 := by sorry
