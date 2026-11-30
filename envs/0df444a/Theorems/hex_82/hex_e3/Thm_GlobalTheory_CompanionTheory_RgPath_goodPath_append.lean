-- Prove2me | Theorems.hex_82.hex_e3.Thm_GlobalTheory_CompanionTheory_RgPath_goodPath_append
-- name    : GlobalTheory.CompanionTheory.RgPath.goodPath_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:55.679027+00:00
-- url     : https://prove2.me/theorems/82e39979-4a20-51ad-9b88-bde09b086760
-- title:
--   Rg Path: good Path append
-- statement:
--   The Rg Path construction uses the good Path append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L43-L47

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

theorem GlobalTheory.CompanionTheory.RgPath.goodPath_append (χ : Fin n → ℂ) (l l' : List (Fin n)) (h : GoodPath χ l)
    (h' : GoodPath (pathEnd χ l) l') : GoodPath χ (l ++ l') := by sorry
