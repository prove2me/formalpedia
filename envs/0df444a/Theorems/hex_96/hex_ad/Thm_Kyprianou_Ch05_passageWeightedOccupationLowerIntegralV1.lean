-- Prove2me | Theorems.hex_96.hex_ad.Thm_Kyprianou_Ch05_passageWeightedOccupationLowerIntegralV1
-- name    : Kyprianou.Ch05.passageWeightedOccupationLowerIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:47:00.077984+00:00
-- url     : https://prove2.me/theorems/96ade8ea-c0d8-4e37-8ad1-99bb6efe8fb3
-- title:
--   Weighted occupation shift in nonnegative lower integrals
-- statement:
--   Replace the time-state kernels by their jointly measurable versions, which agree for all times on one full-measure set. Swap the expectation and time integrals using Tonelli. Apply the actual killed-clock occupation shift pathwise, and swap the integrals back. This gives the lower-integral form of the weighted potential identity.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), occupation reduction

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.passageWeightedOccupationLowerIntegralV1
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
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-beta*z)) ∂(U alpha)) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w : Omega, ENNReal.ofReal
        (if PassageFinite Y death x w ∧
            ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : WithTop NNReal) < death w
          then Real.exp (-alpha * ((passageFiniteTime Y death x w + r.toNNReal : NNReal) : ℝ)
            - beta * Y (passageFiniteTime Y death x w + r.toNNReal) w) else 0) ∂P ∂volume := by sorry
