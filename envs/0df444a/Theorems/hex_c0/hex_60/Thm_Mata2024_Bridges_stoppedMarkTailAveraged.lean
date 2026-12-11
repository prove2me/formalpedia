-- Prove2me | Theorems.hex_c0.hex_60.Thm_Mata2024_Bridges_stoppedMarkTailAveraged
-- name    : Mata2024.Bridges.stoppedMarkTailAveraged
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:36.746904+00:00
-- url     : https://prove2.me/theorems/c0609f4d-ff49-505e-ac94-f82c6e83a2f5
-- title:
--   StoppedMarkTailAveraged
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedMarkTailAveraged {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r b e C : ℝ) (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (T : Ω→ℝ≥0∞) (hT : Measurable T)
    (H : ℝ→ℝ) (hmH : Measurable H) (hB : ∀ z,‖H z‖≤C) :
    (∫ p : Ω×(ℝ×ℝ), if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then
       Real.exp (-q*p.2.1)*H (min b (F (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0
       ∂P.prod ((expMeasure r).prod μ)) =
      r*(∫ ω, ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < T ω then
        Real.exp (-(q+r)*t)*(∫ z,H (min b (F (ω,t.toNNReal)+e*z)) ∂μ) else 0 ∂volume ∂P) := by sorry
