-- Prove2me | Theorems.hex_94.hex_e0.Thm_RefractedLevy2010_Bridges_rampRecognizesHardSolution
-- name    : RefractedLevy2010.Bridges.rampRecognizesHardSolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:30.930452+00:00
-- url     : https://prove2.me/theorems/94e0fb6c-897a-5f27-82dc-abad3044e301
-- title:
--   Smooth ramps recover any actual hard-feedback solution
-- statement:
--   Perturb the input by the integrated rate error along the actual solution. Stability bounds the smooth approximation by that vanishing error.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rampRecognizesHardSolution (F U : ℝ → ℝ) (hU : Measurable U)
    (V r : ℕ → ℝ → ℝ) (hV : ∀ n, Measurable (V n))
    (hrm : ∀ n, Measurable (r n)) (hrx : ∀ n, Monotone (r n))
    (hrb : ∀ n z, 0 ≤ r n z ∧ r n z ≤ 1)
    (b δ : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0)))
    (he : ∀ t ≥ 0, U t = F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)
    (hVeq : ∀ n t, 0 ≤ t → V n t = F t - δ * ∫ s in (0 : ℝ)..t, r n (V n s))
    (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn V U atTop (Icc 0 T)  := by sorry
