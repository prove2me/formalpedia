-- Prove2me | Theorems.hex_74.hex_97.Thm_GlobalTheory_CompanionTheory_RgExhFin_finish
-- name    : GlobalTheory.CompanionTheory.RgExhFin.finish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:53.486393+00:00
-- url     : https://prove2.me/theorems/74970780-9b2f-5ae7-8a5d-e90b8fa5e9e3
-- title:
--   Rg Exh Fin: finish
-- statement:
--   The Rg Exh Fin construction uses the finish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L52-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L52-L148

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_26.hex_ea.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_Development
import Definitions.hex_dc.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharOfScalChar
import Theorems.hex_38.hex_0d.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_finish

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

theorem GlobalTheory.CompanionTheory.RgExhFin.finish : StartMod → PathFin → PathExists → PathEndNat → SimpleDistinct → ScalarCharacterOfL2Embedding → UnitarizableOfL2Embedding →
    IsoFacts → CharOfAlgDS → AlgUniq → DataUniq → DSOfArr → DSOfData → KModOf → ArrCount → Finish := by sorry
