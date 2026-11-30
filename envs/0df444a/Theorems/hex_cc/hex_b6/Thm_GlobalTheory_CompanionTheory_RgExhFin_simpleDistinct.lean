-- Prove2me | Theorems.hex_cc.hex_b6.Thm_GlobalTheory_CompanionTheory_RgExhFin_simpleDistinct
-- name    : GlobalTheory.CompanionTheory.RgExhFin.simpleDistinct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:53.050163+00:00
-- url     : https://prove2.me/theorems/ccb60ba0-80c1-5c95-be68-53544899ec8c
-- title:
--   Rg Exh Fin: simple Distinct
-- statement:
--   The Rg Exh Fin construction uses the simple Distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SimpleDistinct.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SimpleDistinct.lean#L34-L38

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

theorem GlobalTheory.CompanionTheory.RgExhFin.simpleDistinct : CompanionTheory.RgExh.Fin.SimpleDistinct := by sorry
