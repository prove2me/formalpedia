-- Prove2me | Theorems.hex_9f.hex_d2.Thm_Kyprianou_Ch07_exercise7_7RogozinTwoSidedExitAllPartsV2
-- name    : Kyprianou.Ch07.exercise7_7RogozinTwoSidedExitAllPartsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:23:13.685912+00:00
-- url     : https://prove2.me/theorems/9fd27113-25be-59d4-85cb-9cd5ed066442
-- title:
--   Exercise 7.7: stable two-sided exit CDFs, coupled system and Rogozin solution (distribution-law uniqueness correction)
-- statement:
--   All three parts of Exercise 7.7: one-sided exit overshoot CDFs, coupled two-sided CDF equations for the finite subprobability overshoot laws supported on strictly positive overshoots, and the explicit Rogozin formulas conditional on uniqueness within that class. The uniqueness premise concerns the intended distribution laws rather than arbitrary extended-valued measures.
-- source:
--   Kyprianou (2006), Exercise 7.7, printed p. 209; solution pp. 341–342.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Exercise 7.7(i)-(iii): both one-sided exit CDFs, the coupled
two-sided exit equations for positive-overshoot subprobabilities, and the Rogozin explicit solutions. -/
theorem exercise7_7RogozinTwoSidedExitAllPartsV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha rho beta : Real)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hBeta : -1 < beta ∧ beta < 1)
    (hBetaZeroAtOne : alpha = 1 → beta = 0)
    (hStableSymmetry :
      alpha ≠ 1 →
        rho = 1 / 2 +
          Real.arctan (beta * Real.tan (Real.pi * alpha / 2)) /
            (Real.pi * alpha))
    (hRho : 0 < rho ∧ rho < 1)
    (hStableRange : 0 < alpha * rho ∧ alpha * rho < 1 ∧
      0 < alpha * (1 - rho) ∧ alpha * (1 - rho) < 1)
    (hStableScaling : ∀ t : NNReal, 0 < t →
      ∀ B : Set Real, MeasurableSet B →
      P {omega | X t omega ∈ B} =
        P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hBothJumps : 0 < Pi (Set.Ioi 0) ∧ 0 < Pi (Set.Iio 0))
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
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
    ((∀ x y : Real, x ≤ 1 → 0 ≤ y →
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
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x)))) ∧
     validExitPair r l ∧
     eqSystem r l ∧
     ((∀ R L R2 L2 : Real → Measure Real,
        validExitPair R L → validExitPair R2 L2 →
        eqSystem R L → eqSystem R2 L2 →
          ∀ x : Real, 0 < x → x < 1 →
            (∀ B : Set Real, MeasurableSet B →
              R x B = R2 x B ∧ L x B = L2 x B)) →
       ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
         (r x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * alpha * rho) / Real.pi) *
           (1 - x) ^ (alpha * rho) * x ^ (alpha * (1 - rho)) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-alpha * rho) *
               (t + 1) ^ (-alpha * (1 - rho)) /
               (t + 1 - x) ∂volume) ∧
         (l x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * alpha * (1 - rho)) / Real.pi) *
           x ^ (alpha * (1 - rho)) * (1 - x) ^ (alpha * rho) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-alpha * (1 - rho)) *
               (t + 1) ^ (-alpha * rho) /
               (t + x) ∂volume))) := by
  sorry

end Kyprianou.Ch07
