-- Prove2me | Theorems.hex_5e.hex_29.Thm_GlobalTheory_CompanionTheory_RgPath_pathEndNat
-- name    : GlobalTheory.CompanionTheory.RgPath.pathEndNat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:51.593819+00:00
-- url     : https://prove2.me/theorems/5e29170f-6753-5999-a418-293ea1f38d9b
-- title:
--   Rg Path: path End Nat
-- statement:
--   The Rg Path construction uses the path End Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PathEndEqAddNat.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PathEndEqAddNat.lean#L33-L33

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

theorem GlobalTheory.CompanionTheory.RgPath.pathEndNat : CompanionTheory.RgExh.Fin.PathEndNat := by sorry
