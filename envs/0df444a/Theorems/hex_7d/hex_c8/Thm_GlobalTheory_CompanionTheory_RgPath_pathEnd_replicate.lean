-- Prove2me | Theorems.hex_7d.hex_c8.Thm_GlobalTheory_CompanionTheory_RgPath_pathEnd_replicate
-- name    : GlobalTheory.CompanionTheory.RgPath.pathEnd_replicate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:41:09.492353+00:00
-- url     : https://prove2.me/theorems/7dc8613d-a5ed-5753-bdf2-224bdeefdcd6
-- title:
--   Rg Path: path End replicate
-- statement:
--   The Rg Path construction uses the path End replicate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L49-L58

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

theorem GlobalTheory.CompanionTheory.RgPath.pathEnd_replicate (χ : Fin n → ℂ) (s : Fin n) (k : ℕ) :
    pathEnd χ (List.replicate k s) = χ + Pi.single s (k : ℂ) := by sorry
