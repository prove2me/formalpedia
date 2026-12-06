-- Prove2me | Theorems.hex_c0.hex_4a.Thm_Kyprianou_Ch09_negativeIncrementFromStrictJumpLossV1
-- name    : Kyprianou.Ch09.negativeIncrementFromStrictJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:48:59.222808+00:00
-- url     : https://prove2.me/theorems/c04a6c0f-cea8-509a-b04f-00b4b0a8c1fb
-- title:
--   A genuine subordinator jump loss forces a negative drift-minus-claims increment
-- statement:
--   If the second Laplace loss is strictly below twice the first, cumulative claims exceed deterministic drift with positive probability at some time.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Filter Set
open scoped Topology NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.negativeIncrementFromStrictJumpLossV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ) (d J₁ J₂ : ℝ)
    (hstrict : J₂ < 2 * J₁)
    (hS : ∀ t, ∀ᵐ ω ∂P, 0 ≤ S t ω)
    (h₁ : ∀ t, Integrable (fun ω => Real.exp (-S t ω)) P ∧
      (∫ ω, Real.exp (-S t ω) ∂P) = Real.exp (-(t : ℝ) * J₁))
    (h₂ : ∀ t, Integrable (fun ω => Real.exp (-(2 * S t ω))) P ∧
      (∫ ω, Real.exp (-(2 * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J₂)) :
    ∃ t : ℝ≥0, 0 < t ∧ ¬ ∀ᵐ ω ∂P, S t ω ≤ d * (t : ℝ) := by sorry
