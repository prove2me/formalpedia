-- Prove2me | Theorems.hex_99.hex_05.Thm_CompanionTheory_RgExh_dsExhaust
-- name    : CompanionTheory.RgExh.dsExhaust
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:13:08.485795+00:00
-- url     : https://prove2.me/theorems/9905b5a5-39ef-5b52-affc-b97fc6d70cb4
-- title:
--   Rg Exh: ds Exhaust
-- statement:
--   The Rg Exh construction uses the ds Exhaust property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/DsExhaust.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/DsExhaust.lean#L14-L15

import Definitions.hex_30.hex_ec.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_InfinitesimalCharacterShift
import Definitions.hex_d4.hex_23.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_DecayEstimate
import Definitions.hex_e9.hex_05.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_FarRegularExhaustion
import Definitions.hex_fc.hex_db.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ExhaustionFiniteLength
import Definitions.hex_ce.hex_8f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ClassLit
import Mathlib
import Definitions.hex_5c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfOrthogonalCompactUnitaryPolyFun
import Definitions.hex_40.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPq
import Definitions.hex_ad.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputs
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
import Definitions.hex_fb.hex_4c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_DsExhaust
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh

theorem CompanionTheory.RgExh.dsExhaust : GlobalTheory.Dec.DSExhaust := by sorry
