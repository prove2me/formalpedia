-- Prove2me | Theorems.hex_c0.hex_5e.Thm_expUpperTailExtendedRewardV1
-- name    : expUpperTailExtendedRewardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:18:25.275057+00:00
-- url     : https://prove2.me/theorems/c05e22d2-dab6-50f8-b219-dcff94f35241
-- title:
--   Laplace reward from an extended exponential upper tail
-- statement:
--   A measurable nonnegative extended random variable with exponential upper tails is infinite almost surely at rate zero, and at positive rate its finite law is exponential with the corresponding Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_c6.hex_83.Thm_AvramDividend_Classical_avram_a06_finite_real_measures_eq_of_Ioi
import Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

theorem expUpperTailExtendedRewardV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (V : Omega → ENNReal) (hV : Measurable V)
    (phi : ℝ) (hphi : 0 ≤ phi)
    (hTail : ∀ x : ℝ, 0 ≤ x → P.real {w | ENNReal.ofReal x < V w} = Real.exp (-phi*x)) :
    (phi = 0 → ∀ᵐ w ∂P, V w = ⊤) ∧
    (0 < phi → (∀ᵐ w ∂P, V w ≠ ⊤) ∧ ∀ beta : ℝ, 0 < beta →
       (∫ w, (if V w = ⊤ then 0 else Real.exp (-beta * (V w).toReal)) ∂P) =
         phi / (beta + phi)) := by sorry
