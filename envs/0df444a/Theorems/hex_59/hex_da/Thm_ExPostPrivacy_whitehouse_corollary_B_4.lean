-- Prove2me | Theorems.hex_59.hex_da.Thm_ExPostPrivacy_whitehouse_corollary_B_4
-- name    : ExPostPrivacy.whitehouse_corollary_B_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:55:21.060521+00:00
-- url     : https://prove2.me/theorems/59da9aa0-d4b9-5b04-9294-85899e5d32a6
-- title:
--   Whitehouse Corollary B.4 — Conditional continuation of a bridge
-- statement:
--   Given the information at a stopping time, the rest of the path has the law of a bridge from the observed position to the prescribed endpoint over the remaining duration.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Corollary B.4, p. 18

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_corollary_B_4 {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (τ : Ω → ℝ≥0) (ht : bridgeStop (pinned 1 A b B) τ) :
    let X := pinned 1 A b B
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (UnitArc d), MeasurableSet S →
      μ (E ∩ (tailArc X τ ⁻¹' S)) =
        ∫⁻ w in E, μ ((restartArc B (τ w) (X (τ w) w) b) ⁻¹' S) ∂μ := by sorry

end ExPostPrivacy
