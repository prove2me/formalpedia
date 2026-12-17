-- Prove2me | Theorems.hex_6f.hex_63.Thm_CompanionTheory_RgExh_Fin_discreteSeriesClassification_of
-- name    : CompanionTheory.RgExh.Fin.discreteSeriesClassification_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:35:19.973263+00:00
-- url     : https://prove2.me/theorems/6f63c50b-01e4-5827-8d9b-8a3892b8bd3a
-- title:
--   Fin: discrete Series Classification of
-- statement:
--   The Fin construction uses the discrete Series Classification of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/SimpleDistinctness/ClassLit.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/SimpleDistinctness/ClassLit.lean#L22-L23

import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesDetSqrtCoverOfUnitaryClassificatioStatement
import Definitions.hex_ce.hex_8f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ClassLit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Fin

theorem CompanionTheory.RgExh.Fin.discreteSeriesClassification_of (hX : GlobalTheory.Dec.DSExhaust) : GlobalTheory.Published.DiscreteSeriesClassification := by sorry
