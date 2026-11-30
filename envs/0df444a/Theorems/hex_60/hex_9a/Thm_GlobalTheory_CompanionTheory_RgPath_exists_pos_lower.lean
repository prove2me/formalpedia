-- Prove2me | Theorems.hex_60.hex_9a.Thm_GlobalTheory_CompanionTheory_RgPath_exists_pos_lower
-- name    : GlobalTheory.CompanionTheory.RgPath.exists_pos_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:48.255153+00:00
-- url     : https://prove2.me/theorems/609af006-7b16-5a9c-875a-87d3bcdfa332
-- title:
--   Rg Path: exists pos lower
-- statement:
--   The Rg Path construction uses the exists pos lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L10-L18

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgPath.exists_pos_lower {ι : Type*} [Finite ι] (g : ι → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 < g i → e ≤ g i := by sorry
