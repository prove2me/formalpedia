-- Prove2me | Theorems.hex_b6.hex_81.Thm_Kyprianou_Ch05_twoMarkWeightedPassageLIntegralV1
-- name    : Kyprianou.Ch05.twoMarkWeightedPassageLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:01:18.390259+00:00
-- url     : https://prove2.me/theorems/b681c771-e799-4948-b6f6-9d55e4a05c85
-- title:
--   Weighted jump passage moment equals the exponential crossing double integral
-- statement:
--   Weighted jump passage moment equals the exponential crossing double integral
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkWeightedPassageLIntegralV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    [SigmaFinite Pi] [SigmaFinite (U 0)]
    (x q beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
        ENNReal.ofReal (Real.exp (-q*x-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂(U 0) := by sorry
