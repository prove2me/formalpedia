-- Prove2me | Theorems.hex_56.hex_35.Thm_Kyprianou_Ch05_positivePassageMomentLIntegralV1
-- name    : Kyprianou.Ch05.positivePassageMomentLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:59:59.77824+00:00
-- url     : https://prove2.me/theorems/5635fe31-fe03-5d98-8ac9-254ac004ed30
-- title:
--   Positive passage exponential moment is the nonnegative integral against its mark law
-- statement:
--   Positive passage exponential moment is the nonnegative integral against its mark law
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positivePassageMomentLIntegralV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ p, ENNReal.ofReal (Real.exp (-beta*(x-p.2)-gamma*p.1))
        ∂(Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) (P.restrict {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x})) := by sorry
