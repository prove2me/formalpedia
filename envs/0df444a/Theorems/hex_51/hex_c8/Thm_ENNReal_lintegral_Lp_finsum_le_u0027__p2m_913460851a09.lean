-- Prove2me | Theorems.hex_51.hex_c8.Thm_ENNReal_lintegral_Lp_finsum_le_u0027__p2m_913460851a09
-- name    : ENNReal.lintegral_Lp_finsum_le_u0027__p2m_913460851a09
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:04.487216+00:00
-- url     : https://prove2.me/theorems/51c89296-f1bb-462f-8714-81e17216fd97
-- title:
--   ENNReal: lintegral Lp finsum le
-- statement:
--   The source theorem `ENNReal.lintegral_Lp_finsum_le'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L39-L44

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem ENNReal.lintegral_Lp_finsum_le_u0027__p2m_913460851a09 {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    {ι : Type*} {f : ι → α → ENNReal} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) μ) (hp : 1 ≤ p) :
    (∫⁻ (a : α), (∑ i ∈ I, f i a) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ I, (∫⁻ (a : α), f i a ^ p ∂μ) ^ (1 / p) := by sorry
