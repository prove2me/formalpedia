-- Prove2me | Theorems.hex_74.hex_fd.Thm_Kyprianou_Ch05_unkilledPositivePassageMeasureIdentityV1
-- name    : Kyprianou.Ch05.unkilledPositivePassageMeasureIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:57:04.496488+00:00
-- url     : https://prove2.me/theorems/74fd3234-6575-59b8-9785-930844f6c61c
-- title:
--   Finite positive passage marks have the restricted crossing-product law
-- statement:
--   Finite positive passage marks have the restricted crossing-product law
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPositivePassageMeasureIdentityV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x : Real) (hx : 0 < x) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) (P.restrict {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x}) =
      Measure.map (fun p : Real × Real => (p.2-(x-p.1),x-p.1))
        (((U 0).prod Pi).restrict {p : Real × Real | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}) := by sorry
