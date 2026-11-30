-- Prove2me | Theorems.hex_50.hex_48.Thm_Kyprianou_Ch05_creepingProbabilityRealLaplaceV1
-- name    : Kyprianou.Ch05.creepingProbabilityRealLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:36:36.835869+00:00
-- url     : https://prove2.me/theorems/50487e5a-c8b1-5d2c-83da-3676c4df17e2
-- title:
--   creepingProbabilityRealLaplaceV1
-- statement:
--   The positive halfline creeping Laplace transform is d/Phi(theta).
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Theorems.hex_d6.hex_a7.Thm_Kyprianou_Ch05_killedPotential_atomless_of_infiniteActivity
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_aa.hex_1a.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplaceV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingProbabilityRealLaplaceV1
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
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x))).toReal = d / Phi θ := by sorry
