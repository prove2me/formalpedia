-- Prove2me | Theorems.hex_73.hex_71.Thm_Kyprianou_Ch05_killedBivariatePassageDiscountedPathFunctionalV1
-- name    : Kyprianou.Ch05.killedBivariatePassageDiscountedPathFunctionalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:43:45.16413+00:00
-- url     : https://prove2.me/theorems/73711c30-e50c-428e-b7d6-40c625a0c198
-- title:
--   Measurable discounted bivariate first passage functional
-- statement:
--   The killed bivariate first passage quadruple event probability is the integral of a measurable whole-path functional, whose restriction to monotone right-continuous paths is the unique discounted marked crossing sum.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedBivariatePassageDiscountedPathFunctionalV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d e : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : IsKilledBivariateSubordinator P X Y death η d e Pi)
    (hLeftX : IsLeftLimitVersion P X Xleft) (hLeftY : IsLeftLimitVersion P Y Yleft)
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hBp : B ⊆ Icc (0 : ℝ) x) (hAp : A ⊆ Ioi (0 : ℝ)) :
    ∃ H : (NNReal → ℝ × ℝ) → ENNReal, Measurable H ∧
      P {w | PassageFinite Y death x w ∧
        (X (passageFiniteTime Y death x w) w-Xleft (passageFiniteTime Y death x w) w) ∈ T ∧
        Xleft (passageFiniteTime Y death x w) w ∈ S ∧
        x-Yleft (passageFiniteTime Y death x w) w ∈ B ∧
        Y (passageFiniteTime Y death x w) w-x ∈ A} =
        ∫⁻ f, H f ∂(P.map (fun w t => (X t w,Y t w))) ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        H (fun t => (f t,g t)) =
          ∑' t : NNReal, if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
            g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
            f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
          then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by sorry
