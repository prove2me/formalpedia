-- Prove2me | Theorems.hex_56.hex_94.Thm_continuousParameterizedComplexSemigroupExponentV1
-- name    : continuousParameterizedComplexSemigroupExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:49:55.333342+00:00
-- url     : https://prove2.me/theorems/5694ce6b-9f69-5d44-8c36-146fdb2b9ea9
-- title:
--   Continuous exponent of parametrized complex semigroups
-- statement:
--   A continuously parametrized family of continuous complex multiplicative semigroups starting at one has a continuous exponent, provided both time evaluations and finite time integrals are continuous in the parameter. The exponent is the quotient of one minus the endpoint value by the time integral wherever the latter is nonzero.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem continuousParameterizedComplexSemigroupExponentV1
    {A : Type} [TopologicalSpace A] (g : A → ℝ → ℂ)
    (hg : ∀ a, Continuous (g a)) (h0 : ∀ a, g a 0 = 1)
    (hm : ∀ a s t, 0 ≤ s → 0 ≤ t → g a (s+t) = g a s * g a t)
    (hpar : ∀ T, 0 < T → Continuous (fun a => g a T))
    (hint : ∀ T, 0 < T → Continuous (fun a => ∫ t in 0..T, g a t)) :
    ∃ k : A → ℂ, Continuous k ∧
      (∀ a t, 0 ≤ t → g a t = Complex.exp (-(↑t:ℂ) * k a)) ∧
      (∀ a T, 0 < T → (∫ t in 0..T, g a t) ≠ 0 →
        k a = (1 - g a T) / (∫ t in 0..T, g a t)) := by sorry
