-- Prove2me | Theorems.hex_a7.hex_78.Thm_GlobalTheory_CompanionTheory_RgPath_pathEnd_eq_add_nat
-- name    : GlobalTheory.CompanionTheory.RgPath.pathEnd_eq_add_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:51.033148+00:00
-- url     : https://prove2.me/theorems/a778e64e-18f8-5fe6-b6cd-60e4dc255db2
-- title:
--   Rg Path: path End eq add nat
-- statement:
--   The Rg Path construction uses the path End eq add nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PathEndEqAddNat.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PathEndEqAddNat.lean#L8-L31

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_83.hex_05.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PathEndEqAddNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
open CompanionTheory.RgExh

theorem GlobalTheory.CompanionTheory.RgPath.pathEnd_eq_add_nat {n : ℕ} (ss : List (_root_.Fin n)) :
    ∀ χ : _root_.Fin n → ℂ, ∃ m : _root_.Fin n → ℕ, pathEnd χ ss = χ + (fun a => (m a : ℂ)) ∧
      ∀ a, a ∈ ss → 1 ≤ m a := by sorry
