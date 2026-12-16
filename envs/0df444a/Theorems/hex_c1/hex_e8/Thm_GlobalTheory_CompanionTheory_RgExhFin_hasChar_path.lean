-- Prove2me | Theorems.hex_c1.hex_e8.Thm_GlobalTheory_CompanionTheory_RgExhFin_hasChar_path
-- name    : GlobalTheory.CompanionTheory.RgExhFin.hasChar_path
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:28.650066+00:00
-- url     : https://prove2.me/theorems/c1e899b0-6dd1-5e6b-8986-e83b9f76a155
-- title:
--   Rg Exh Fin: has Char path
-- statement:
--   The Rg Exh Fin construction uses the has Char path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L17-L21

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_26.hex_ea.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_Development
import Definitions.hex_dc.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharOfScalChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFin
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.LK (IsKMod LocFin IsMin)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgExhFin.hasChar_path (hS : StepChar) (ss : List (Fin n)) :
    ∀ (X : GMod n) (χ : Fin n → ℂ), HasChar X χ → HasChar (path X χ ss) (pathEnd χ ss) := by sorry
