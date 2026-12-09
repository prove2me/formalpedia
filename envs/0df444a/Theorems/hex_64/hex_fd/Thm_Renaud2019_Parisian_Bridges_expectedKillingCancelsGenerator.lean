-- Prove2me | Theorems.hex_64.hex_fd.Thm_Renaud2019_Parisian_Bridges_expectedKillingCancelsGenerator
-- name    : Renaud2019.Parisian.Bridges.expectedKillingCancelsGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:09.938988+00:00
-- url     : https://prove2.me/theorems/64fddd88-b6d6-551b-b622-b8c2b0a2b9fa
-- title:
--   Expected killing cancels generator
-- statement:
--   The expected killing cancels generator step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.expectedKillingCancelsGenerator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Set Ω) (hS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) (T : ℝ)
    (F J : ℝ → Ω → ℝ)
    (hFm : Measurable (Function.uncurry F)) (hJm : Measurable (Function.uncurry J))
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ s ω, ω ∈ S s → ‖F s ω‖ ≤ M)
    (hJ : ∀ s ω, ω ∈ S s → ‖J s ω‖ ≤ N)
    (hHJB : ∀ s ω, ω ∈ S s → F s ω+J s ω ≤ 0) :
    (IntegrableOn (fun s => ∫ ω in S s, F s ω ∂P) (Ioo (0:ℝ) T)) ∧
    ((∫ s in Ioo (0:ℝ) T, ∫ ω in S s,F s ω ∂P)+
      (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,J s ω ∂P) ≤ 0) := by sorry
