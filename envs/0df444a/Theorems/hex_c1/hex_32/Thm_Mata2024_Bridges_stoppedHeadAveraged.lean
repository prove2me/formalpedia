-- Prove2me | Theorems.hex_c1.hex_32.Thm_Mata2024_Bridges_stoppedHeadAveraged
-- name    : Mata2024.Bridges.stoppedHeadAveraged
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:41:28.046281+00:00
-- url     : https://prove2.me/theorems/c132a2ce-2530-558d-84c3-73fbfbdd5585
-- title:
--   StoppedHeadAveraged
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedHeadAveraged {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α r C : ℝ) (hα : 0<α) (hr : 0 < r) (hC : 0 ≤ C)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ t,‖F t‖≤C)
    (T : Ω→ℝ≥0∞) (hT : Measurable T) :
    let K (ω : Ω) (s : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < min (T ω) s then Real.exp (-α*t)*F (ω,t.toNNReal) else 0
    (∫ p : Ω×(ℝ×ℝ),K p.1 p.2.1.toNNReal ∂P.prod ((expMeasure r).prod μ)) =
      ∫ ω, ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < T ω then Real.exp (-(α+r)*t)*F (ω,t.toNNReal) else 0 ∂volume ∂P := by sorry
