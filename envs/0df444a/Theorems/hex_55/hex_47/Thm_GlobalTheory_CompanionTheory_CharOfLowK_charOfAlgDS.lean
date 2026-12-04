-- Prove2me | Theorems.hex_55.hex_47.Thm_GlobalTheory_CompanionTheory_CharOfLowK_charOfAlgDS
-- name    : GlobalTheory.CompanionTheory.CharOfLowK.charOfAlgDS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:49.215824+00:00
-- url     : https://prove2.me/theorems/5547b48b-1d67-5688-be98-9209487b8147
-- title:
--   Char Of Low K: char Of Alg DS
-- statement:
--   The Char Of Low K construction uses the char Of Alg DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPermOfCapPEq.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPermOfCapPEq.lean#L47-L64

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_98.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Definitions.hex_58.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPermOfCapPEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharOfLowK

theorem GlobalTheory.CompanionTheory.CharOfLowK.charOfAlgDS : CompanionTheory.RgExh.Fin.CharOfAlgDS := by sorry
