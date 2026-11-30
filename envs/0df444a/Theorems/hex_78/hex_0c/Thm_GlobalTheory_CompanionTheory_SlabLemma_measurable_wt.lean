-- Prove2me | Theorems.hex_78.hex_0c.Thm_GlobalTheory_CompanionTheory_SlabLemma_measurable_wt
-- name    : GlobalTheory.CompanionTheory.SlabLemma.measurable_wt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:59:59.819289+00:00
-- url     : https://prove2.me/theorems/780c0049-994d-5702-bd25-13caf6c99028
-- title:
--   Slab Lemma: measurable wt
-- statement:
--   The Slab Lemma construction uses the measurable wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L22-L24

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

theorem GlobalTheory.CompanionTheory.SlabLemma.measurable_wt (c : ℝ) : Measurable (wt c) := by sorry
