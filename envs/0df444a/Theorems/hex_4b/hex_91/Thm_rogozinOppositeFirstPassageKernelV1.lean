-- Prove2me | Theorems.hex_4b.hex_91.Thm_rogozinOppositeFirstPassageKernelV1
-- name    : rogozinOppositeFirstPassageKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:14.680931+00:00
-- url     : https://prove2.me/theorems/4b91b29c-4477-50ee-a1ef-8ff5e2fc513f
-- title:
--   rogozinOppositeFirstPassageKernelV1
-- statement:
--   Automatically extracted helper theorem rogozinOppositeFirstPassageKernelV1 from oversized parent candidate 58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50.
-- source:
--   candidate-decomposition:c115ae59-4461-5520-9378-7a01c0c84978:58080bc6e4be5a7dc5e00d56324c2b322846228f7af9c0ce6cf7237cd6dd1c50

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem rogozinOppositeFirstPassageKernelV1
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
    (∀ u : ℝ, 0 ≤ rogozinPhi (alpha * rho) u ∧ 0 ≤ rogozinPhi (alpha * (1-rho)) u) ∧
    ∀ x y : ℝ, 0 < x → x < 1 → 0 ≤ y →
      ((P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧
      x + X (T.untopD 0) w ≤ 1+y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi (alpha * rho) (y/(1+z)) ∂(lowerExitOvershootLaw P X x)) ∧
      ((P {w | let T := firstDownOfZero X x w
      firstUpOfOne X x w < T ∧ T ≠ ⊤ ∧
      -(x + X (T.untopD 0) w) ≤ y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi (alpha * (1-rho)) (y/(1+z)) ∂(upperExitOvershootLaw P X x)) := by sorry
