-- Prove2me | Theorems.hex_c7.hex_3e.Thm_KLP2012_Bridges_splitCappedCash
-- name    : KLP2012.Bridges.splitCappedCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:30.125854+00:00
-- url     : https://prove2.me/theorems/c73e5c3c-e3ef-5f47-ad41-c56e3fa217c8
-- title:
--   Split constant-capped cash into early and late components
-- statement:
--   The early cash is at most cap times elapsed time. A rate that waits until the cutoff earns only the late component.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.splitCappedCash {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q δ : ℝ) (hq : 0<q) (hδ : 0≤δ) (s : ℝ≥0) (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    let C (ω : Ω) := ∫ t in {t : ℝ|0≤t ∧ t≤(s:ℝ) ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ
    let E (ω : Ω) := ∫ t in {t : ℝ|(s:ℝ)<t ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ
    Integrable C P ∧ Integrable E P ∧ (∫ ω,C ω ∂P)≤δ*(s:ℝ) ∧
    (∀ ω,(∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<T ω},Real.exp (-q*t)*δ)=C ω+E ω) ∧
    (∀ ω,(∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<T ω},
        Real.exp (-q*t)*(if s<t.toNNReal then δ else 0))=E ω)  := by sorry
