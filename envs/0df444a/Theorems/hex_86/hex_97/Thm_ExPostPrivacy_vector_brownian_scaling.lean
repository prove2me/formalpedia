-- Prove2me | Theorems.hex_86.hex_97.Thm_ExPostPrivacy_vector_brownian_scaling
-- name    : ExPostPrivacy.vector_brownian_scaling
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:40:54.501574+00:00
-- url     : https://prove2.me/theorems/869759fb-f52d-5a01-85f4-c6f81eb9173c
-- title:
--   Path law under Brownian space-time scaling
-- statement:
--   For any positive C the process t ↦ √C B(t/C) has the same law as the original vector Brownian motion on the full product path space.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma B.2.

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem vector_brownian_scaling {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ) (C : ℝ≥0) (hC : 0 < C) :
    μ.map (fun w t => Real.sqrt C • B (t / C) w) = μ.map (fun w t => B t w) := by sorry

end ExPostPrivacy
