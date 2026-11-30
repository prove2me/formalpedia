-- Prove2me | Theorems.hex_60.hex_97.Thm_Kyprianou_Ch05_passageWeightedFutureFactorOfZeroUnkilledExponentV1
-- name    : Kyprianou.Ch05.passageWeightedFutureFactorOfZeroUnkilledExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:18:24.95346+00:00
-- url     : https://prove2.me/theorems/60970e46-f22c-4bb3-9cec-c4cf055f345a
-- title:
--   Weighted future factor for a zero unkilled exponent
-- statement:
--   A zero unkilled unit Laplace exponent implies all paths are zero almost surely. A nonnegative level is never strictly crossed, so both finite-passage-weighted integrals vanish.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), future factor reduction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.passageWeightedFutureFactorOfZeroUnkilledExponentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (hzero : Phi 1 = eta) :
    ∀ s : NNReal,
      (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P) =
      Real.exp (-(s : Real) * (alpha + Phi beta)) * exponentialFirstPassageMoment P Y death alpha beta x := by sorry
