-- Prove2me | Theorems.hex_52.hex_68.Thm_GlobalTheory_TsumCpowHol_aestronglyMeasurable_tsum_of_ae_summable
-- name    : GlobalTheory.TsumCpowHol.aestronglyMeasurable_tsum_of_ae_summable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:55.841953+00:00
-- url     : https://prove2.me/theorems/5268dc0d-1399-4887-9c33-351b593e5fcb
-- title:
--   Tsum Cpow Hol: aestrongly Measurable tsum of ae summable
-- statement:
--   The Tsum Cpow Hol construction uses the aestrongly Measurable tsum of ae summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L44-L51

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol

theorem GlobalTheory.TsumCpowHol.aestronglyMeasurable_tsum_of_ae_summable {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] (g : ι → α → ℂ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hs : ∀ᵐ x ∂μ, Summable (fun i => g i x)) :
    AEStronglyMeasurable (fun x => ∑' i, g i x) μ := by sorry
