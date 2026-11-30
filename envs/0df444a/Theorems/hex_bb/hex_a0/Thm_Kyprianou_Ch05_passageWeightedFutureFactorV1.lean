-- Prove2me | Theorems.hex_bb.hex_a0.Thm_Kyprianou_Ch05_passageWeightedFutureFactorV1
-- name    : Kyprianou.Ch05.passageWeightedFutureFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:45.924571+00:00
-- url     : https://prove2.me/theorems/bba0c939-7ef4-5b53-874b-b2bb7e9ea6a5
-- title:
--   Killed weighted passage future factor
-- statement:
--   By strong Markov at the unkilled passage clock and the independent exponential lifetime, the expected alive weighted future observable factors into the first-passage moment and the killed Laplace semigroup.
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

theorem Kyprianou.Ch05.passageWeightedFutureFactorV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x) :
    ∀ s : NNReal,
      (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P) =
      Real.exp (-(s : Real) * (alpha + Phi beta)) * exponentialFirstPassageMoment P Y death alpha beta x := by sorry
