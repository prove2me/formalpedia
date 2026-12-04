-- Prove2me | Theorems.hex_9b.hex_fc.Thm_GlobalTheory_CompanionTheory_Labels_sum_filter_swap
-- name    : GlobalTheory.CompanionTheory.Labels.sum_filter_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:04.722638+00:00
-- url     : https://prove2.me/theorems/9bfcf9c9-74e8-5bb5-98e2-bf6d15b673e4
-- title:
--   Labels: sum filter swap
-- statement:
--   The Labels construction uses the sum filter swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L37-L39

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_44.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LabelTracking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Labels
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Labels.sum_filter_swap (χ : Fin n → ℂ) (L : Fin n → Fin 3) {r s : Fin n} (h : χ r = χ s) (a : Fin 3) :
    ∑ i ∈ univ.filter (fun i => (L ∘ Equiv.swap r s) i = a), χ i = ∑ i ∈ univ.filter (fun i => L i = a), χ i := by sorry
