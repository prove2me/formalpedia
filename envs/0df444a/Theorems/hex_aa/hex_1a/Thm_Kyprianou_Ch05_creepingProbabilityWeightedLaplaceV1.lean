-- Prove2me | Theorems.hex_aa.hex_1a.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplaceV1
-- name    : Kyprianou.Ch05.creepingProbabilityWeightedLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:40:39.714955+00:00
-- url     : https://prove2.me/theorems/aa1a882f-170b-56d8-8d28-a3065c251494
-- title:
--   creepingProbabilityWeightedLaplaceV1
-- statement:
--   Compute the Laplace transform of the exact creeping mass by subtracting the strict overshoot contribution from the total finite-passage mass. The resulting weighted occupation transform is drift times the potential transform.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingProbabilityWeightedLaplaceV1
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
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
    ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal d * (∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-θ*z)) ∂U 0) := by sorry
