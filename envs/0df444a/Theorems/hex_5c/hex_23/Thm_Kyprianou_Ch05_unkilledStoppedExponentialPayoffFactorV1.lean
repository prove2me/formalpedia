-- Prove2me | Theorems.hex_5c.hex_23.Thm_Kyprianou_Ch05_unkilledStoppedExponentialPayoffFactorV1
-- name    : Kyprianou.Ch05.unkilledStoppedExponentialPayoffFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:09:54.151006+00:00
-- url     : https://prove2.me/theorems/5c234c18-8eee-4ca1-a7ca-f3daadfdf0ff
-- title:
--   Exponential stopped-payoff factor under the unkilled path law
-- statement:
--   The almost surely finite strict passage clock has a stopped time and landing mark independent of the shifted future path. Split the exponential at the clock, apply the stopped-product lower-integral formula, evaluate the future exponential using the one-time Laplace law, and combine the deterministic elapsed-time discount with the Laplace factor.
-- source:
--   Kyprianou (2006), Exercise 5.5(ii), future factor reduction

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.unkilledStoppedExponentialPayoffFactorV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (Phi : ℝ → ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (x alpha beta : ℝ) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 ≤ x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤) (s : NNReal) :
    let r := fun w => (T (x,fun t => Y t w)).toNNReal
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*((r w+s : NNReal) : ℝ)
        - beta * Y (r w+s) w)) ∂P) =
    ENNReal.ofReal (Real.exp (-(s : ℝ)*(alpha+Phi beta))) *
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*(r w : ℝ)
        - beta * Y (r w) w)) ∂P := by sorry
