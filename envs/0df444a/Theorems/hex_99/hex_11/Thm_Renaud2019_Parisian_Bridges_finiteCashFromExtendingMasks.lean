-- Prove2me | Theorems.hex_99.hex_11.Thm_Renaud2019_Parisian_Bridges_finiteCashFromExtendingMasks
-- name    : Renaud2019.Parisian.Bridges.finiteCashFromExtendingMasks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:03.195077+00:00
-- url     : https://prove2.me/theorems/9911ba86-4c47-5c8f-a501-6ae904092d86
-- title:
--   Finite cash from extending masks
-- statement:
--   The finite cash from extending masks step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.finiteCashFromExtendingMasks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω → Measure ℝ) (w : Ω → ℝ → ℝ≥0∞) (T : ℝ)
    (S : ℕ → Ω → Set ℝ)
    (hS : ∀ ω, Monotone (fun n => S n ω))
    (hExh : ∀ ω, ⋃ n, S n ω = Icc (0:ℝ) T)
    (hm : ∀ n, Measurable (fun ω => ∫⁻ t in S n ω,w ω t ∂μ ω))
    (V : ℝ≥0∞)
    (hb : ∀ n, (∫⁻ ω, ∫⁻ t in S n ω,w ω t ∂μ ω ∂P) ≤ V) :
    (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) T,w ω t ∂μ ω ∂P) ≤ V := by sorry
