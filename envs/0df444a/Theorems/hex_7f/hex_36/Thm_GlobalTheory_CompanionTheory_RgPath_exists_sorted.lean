-- Prove2me | Theorems.hex_7f.hex_36.Thm_GlobalTheory_CompanionTheory_RgPath_exists_sorted
-- name    : GlobalTheory.CompanionTheory.RgPath.exists_sorted
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:54.701678+00:00
-- url     : https://prove2.me/theorems/7f367553-2430-53bd-be61-0bc22afa379c
-- title:
--   Rg Path: exists sorted
-- statement:
--   The Rg Path construction uses the exists sorted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L20-L35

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

theorem GlobalTheory.CompanionTheory.RgPath.exists_sorted (f : Fin n → ℝ) (hf : Function.Injective f) :
    ∃ l : List (Fin n), l.Pairwise (fun a b => f b < f a) ∧ ∀ a, a ∈ l := by sorry
