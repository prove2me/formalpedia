-- Prove2me | Theorems.hex_4e.hex_92.Thm_rpow_lintegral_le
-- name    : rpow_lintegral_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:29.273585+00:00
-- url     : https://prove2.me/theorems/4e92bfbe-3a9f-4df6-9ef2-a76d947b30b6
-- title:
--   rpow lintegral le
-- statement:
--   The source theorem `rpow_lintegral_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L10-L20

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

theorem rpow_lintegral_le {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, f x ∂μ) ^ r ≤ (μ Set.univ) ^ (r - 1) * ∫⁻ x, (f x) ^ r ∂μ := by sorry
