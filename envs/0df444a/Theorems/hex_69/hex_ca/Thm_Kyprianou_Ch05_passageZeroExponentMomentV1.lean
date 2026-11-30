-- Prove2me | Theorems.hex_69.hex_ca.Thm_Kyprianou_Ch05_passageZeroExponentMomentV1
-- name    : Kyprianou.Ch05.passageZeroExponentMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:47.55579+00:00
-- url     : https://prove2.me/theorems/69ca2a19-a94a-4fc1-9aea-bd2666fe62fc
-- title:
--   Zero exponent and zero discount boundary
-- statement:
--   The nonnegative exponent and discount imply alpha=0; for beta=0 the observable is the indicator of finite passage. For beta>0 the unit Laplace transform forces the entire subordinator path to vanish almost surely, so a positive level is never crossed.
-- source:
--   Kyprianou (2006), Exercise 5.5 and Exercise 5.8; supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.passageZeroExponentMomentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 < x)
    (hc : alpha + Phi beta = 0) :
      (beta = 0 → exponentialFirstPassageMoment P Y death alpha beta x =
        (P {w : Omega | PassageFinite Y death x w}).toReal) ∧
      (0 < beta → exponentialFirstPassageMoment P Y death alpha beta x = 0) := by sorry
