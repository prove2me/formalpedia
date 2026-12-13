-- Prove2me | Theorems.hex_5f.hex_d4.Thm_RefractedLevy2010_Bridges_aeMonotoneClocksAtMeanContinuity
-- name    : RefractedLevy2010.Bridges.aeMonotoneClocksAtMeanContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:15.175422+00:00
-- url     : https://prove2.me/theorems/5fd491a8-8418-5a43-8a04-78179baebf92
-- title:
--   Almost-sure clock limits at continuity points of the mean
-- statement:
--   Almost-sure clock limits at continuity points of the mean.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.aeMonotoneClocksAtMeanContinuity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ℝ → Ω → ℝ≥0∞) (hC : ∀ t,AEMeasurable (C t) P)
    (hm : ∀ ω, Monotone (fun t => C t ω)) :
    let G (x : ℝ≥0∞) := (x⁻¹+1)⁻¹
    let E (t : ℝ) := ∫⁻ ω,G (C t ω) ∂P
    Countable {t | ¬ContinuousAt E t} ∧
    ∀ (t : ℝ) (l r : ℕ → ℝ), ContinuousAt E t →
      Monotone l → Antitone r →
      (∀ n,l n ≤ t) → (∀ n,t ≤ r n) →
      Tendsto l atTop (𝓝 t) → Tendsto r atTop (𝓝 t) →
      ∀ᵐ ω ∂P, Tendsto (fun n => C (l n) ω) atTop (𝓝 (C t ω)) ∧
        Tendsto (fun n => C (r n) ω) atTop (𝓝 (C t ω))  := by sorry
