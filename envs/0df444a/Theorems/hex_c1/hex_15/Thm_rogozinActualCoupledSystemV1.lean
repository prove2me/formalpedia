-- Prove2me | Theorems.hex_c1.hex_15.Thm_rogozinActualCoupledSystemV1
-- name    : rogozinActualCoupledSystemV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:16:40.092057+00:00
-- url     : https://prove2.me/theorems/c115ae59-4461-5520-9378-7a01c0c84978
-- title:
--   rogozinActualCoupledSystemV1
-- statement:
--   Automatically extracted helper theorem rogozinActualCoupledSystemV1 from oversized parent candidate ce6aecea928cd52d9b17aeeac373136b94737420c71297e5f14f5c64762c9391.
-- source:
--   candidate-decomposition:9fd27113-25be-59d4-85cb-9cd5ed066442:ce6aecea928cd52d9b17aeeac373136b94737420c71297e5f14f5c64762c9391

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem rogozinActualCoupledSystemV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)

    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega)))
    (hOne :
    (∀ x y : Real, x ≤ 1 → 0 ≤ y →
       P {omega | let tau := firstUpOfOne X x omega
         tau ≠ ⊤ ∧
         x + X (tau.untopD 0) omega ≤ 1 + y} =
         (if x = 1 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * rho) (y / (1 - x))))) ∧
     (∀ x y : Real, 0 ≤ x → 0 ≤ y →
       P {omega | let tau := firstDownOfZero X x omega
         tau ≠ ⊤ ∧
         -(x + X (tau.untopD 0) omega) ≤ y} =
         (if x = 0 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x))))) :
    let r : Real → Measure Real := upperExitOvershootLaw P X
    let l : Real → Measure Real := lowerExitOvershootLaw P X
    let validExitPair : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x : Real, 0 < x → x < 1 →
        R x Set.univ ≤ 1 ∧ L x Set.univ ≤ 1 ∧
        R x (Set.Iic 0) = 0 ∧ L x (Set.Iic 0) = 0
    let eqSystem : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
        ((R x (Set.Iic y)).toReal =
          rogozinPhi (alpha * rho) (y / (1 - x)) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * rho) (y / (1 + z)) ∂(L x)) ∧
        ((L x (Set.Iic y)).toReal =
          rogozinPhi (alpha * (1 - rho)) (y / x) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * (1 - rho)) (y / (1 + z)) ∂(R x))
    validExitPair r l ∧ eqSystem r l := by sorry
