-- Prove2me | Theorems.hex_53.hex_5b.Thm_GlobalTheory_CompanionTheory_RgSteps_locFin_tens
-- name    : GlobalTheory.CompanionTheory.RgSteps.locFin_tens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:53.650801+00:00
-- url     : https://prove2.me/theorems/535b996c-d7fd-5286-ba3d-dddb75f9c89b
-- title:
--   Rg Steps: loc Fin tens
-- statement:
--   The Rg Steps construction uses the loc Fin tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteDimensionalComapSubtype.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteDimensionalComapSubtype.lean#L14-L41

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_43.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimensionalComapSubtype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgSteps
open CompanionTheory.RgExh
open Formalism.REAL (GlRel IsWeight)
open CompanionTheory.D.LK (LocFin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgSteps.locFin_tens (ε : Fin n → Bool) (X : GMod n) (h : LocFin ε X.E) : LocFin ε (tens X).E := by sorry
