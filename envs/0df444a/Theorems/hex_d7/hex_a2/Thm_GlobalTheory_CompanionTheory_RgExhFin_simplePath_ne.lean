-- Prove2me | Theorems.hex_d7.hex_a2.Thm_GlobalTheory_CompanionTheory_RgExhFin_simplePath_ne
-- name    : GlobalTheory.CompanionTheory.RgExhFin.simplePath_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:52.207406+00:00
-- url     : https://prove2.me/theorems/d7a2bf70-7d24-5f42-81c7-9fd704d564e5
-- title:
--   Rg Exh Fin: simple Path ne
-- statement:
--   The Rg Exh Fin construction uses the simple Path ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SimpleDistinct.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SimpleDistinct.lean#L12-L32

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_7e.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SimpleDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFin
open CompanionTheory.RgExh

theorem GlobalTheory.CompanionTheory.RgExhFin.simplePath_ne {n : ℕ} (ss : List (Fin n)) :
    ∀ χ : Fin n → ℂ, SimplePath χ ss → ∀ r s, r ≠ s → (r ∈ ss ∨ s ∈ ss) → χ r ≠ χ s := by sorry
