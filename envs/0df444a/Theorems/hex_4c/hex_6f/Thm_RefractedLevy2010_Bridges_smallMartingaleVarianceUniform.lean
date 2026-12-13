-- Prove2me | Theorems.hex_4c.hex_6f.Thm_RefractedLevy2010_Bridges_smallMartingaleVarianceUniform
-- name    : RefractedLevy2010.Bridges.smallMartingaleVarianceUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:59.507708+00:00
-- url     : https://prove2.me/theorems/4c6f7e9b-d77a-59a9-af0e-8ff9f066830d
-- title:
--   Small martingale terminal variance gives a compact uniform bound
-- statement:
--   Small martingale terminal variance gives a compact uniform bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.smallMartingaleVarianceUniform {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : ℕ → Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) (𝓕 n) P)
    (hR : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s => M n s ω) (Ici t) t)
    (hI : ∀ n t, Integrable (fun ω => (M n t ω)^2) P)
    (hVar : ∀ t, Tendsto (fun n => ∫ ω,(M n t ω)^2 ∂P) atTop (𝓝 0)) :
    ∀ K : ℝ≥0, ∀ ε > (0 : ℝ),
      Tendsto (fun n => P {ω | ∃ t ≤ K, ε < |M n t ω|}) atTop (𝓝 0)  := by sorry
