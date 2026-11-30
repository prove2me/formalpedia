-- Prove2me | Theorems.hex_70.hex_e7.Thm_Kyprianou_Ch05_positivePassageMomentDoubleIntegralV1
-- name    : Kyprianou.Ch05.positivePassageMomentDoubleIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:59:58.888253+00:00
-- url     : https://prove2.me/theorems/70e79859-0d7e-5b6c-94cc-a7fc13dbc50d
-- title:
--   The marked positive passage moment is a double crossing integral
-- statement:
--   The marked positive passage moment is a double crossing integral
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePassageMomentDoubleIntegralV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
        ENNReal.ofReal (Real.exp (-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂U 0 := by sorry
