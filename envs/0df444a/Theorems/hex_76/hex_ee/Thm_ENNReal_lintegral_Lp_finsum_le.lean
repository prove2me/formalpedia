-- Prove2me | Theorems.hex_76.hex_ee.Thm_ENNReal_lintegral_Lp_finsum_le
-- name    : ENNReal.lintegral_Lp_finsum_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:03.467516+00:00
-- url     : https://prove2.me/theorems/76ee60f8-b411-4845-b4b0-94163017e183
-- title:
--   ENNReal: lintegral Lp finsum le
-- statement:
--   The source theorem `ENNReal.lintegral_Lp_finsum_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L24-L37

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem ENNReal.lintegral_Lp_finsum_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i) a ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p) := by sorry
