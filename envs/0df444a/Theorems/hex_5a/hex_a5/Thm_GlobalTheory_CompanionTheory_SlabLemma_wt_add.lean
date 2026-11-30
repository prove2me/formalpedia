-- Prove2me | Theorems.hex_5a.hex_a5.Thm_GlobalTheory_CompanionTheory_SlabLemma_wt_add
-- name    : GlobalTheory.CompanionTheory.SlabLemma.wt_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:56.89654+00:00
-- url     : https://prove2.me/theorems/5aa5a705-d3aa-595c-a039-2da5e6e09c91
-- title:
--   Slab Lemma: wt add
-- statement:
--   The Slab Lemma construction uses the wt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L11-L16

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SlabStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabLemma

theorem GlobalTheory.CompanionTheory.SlabLemma.wt_add (c s t : ℝ) : wt c (s + t) = wt c s * wt c t := by sorry
