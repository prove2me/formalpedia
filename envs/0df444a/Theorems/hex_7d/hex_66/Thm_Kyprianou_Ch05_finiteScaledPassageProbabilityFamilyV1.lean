-- Prove2me | Theorems.hex_7d.hex_66.Thm_Kyprianou_Ch05_finiteScaledPassageProbabilityFamilyV1
-- name    : Kyprianou.Ch05.finiteScaledPassageProbabilityFamilyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:40:50.34509+00:00
-- url     : https://prove2.me/theorems/7d66206c-1210-40cf-ae45-4ce963a40410
-- title:
--   Scaled finite passage laws form a family of probability measures
-- statement:
--   Scaled finite passage laws form a family of probability measures
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.finiteScaledPassageProbabilityFamilyV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hPhi : 0 < Phi 1) :
    ∃ M : Real → ProbabilityMeasure (Real × Real),
      ∀ x : Real, 0 < x →
        ((M x : Measure (Real × Real)) = Measure.map
          (fun w : Omega => (passageOvershoot Y death x w / x,
            passageUndershoot Y Yleft death x w / x)) P) ∧
        (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
          (∫ z, f z ∂(M x : Measure (Real × Real))) =
            scaledPassageTestExpectation P Y Yleft death x f) := by sorry
