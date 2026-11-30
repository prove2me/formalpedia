-- Prove2me | Theorems.hex_d9.hex_67.Thm_Kyprianou_Ch05_noDepartureByJumpInfiniteActivityV1
-- name    : Kyprianou.Ch05.noDepartureByJumpInfiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:46.543818+00:00
-- url     : https://prove2.me/theorems/d967ab3c-b31d-47d0-bff2-95f36919267d
-- title:
--   noDepartureByJumpInfiniteActivityV1
-- statement:
--   Use the existing joint passage law and atomless potential to exclude a jump whose left endpoint is the prescribed level. This complements M8's exclusion of exact right-endpoint landing.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.noDepartureByJumpInfiniteActivityV1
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
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) (x : ℝ) (hx : 0 < x) :
    P {w | PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w = 0} = 0 := by sorry
