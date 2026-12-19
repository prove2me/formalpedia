-- Prove2me | Theorems.hex_cc.hex_35.Thm_SelfIntersectionVolumeEstimates_height_lower_bound_general
-- name    : SelfIntersectionVolumeEstimates.height_lower_bound_general
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:18:01.698538+00:00
-- url     : https://prove2.me/theorems/cc358bda-81e7-5711-8558-4fe3e5d043ad
-- title:
--   Self Intersection Volume Estimates: height lower bound general
-- statement:
--   The Self Intersection Volume Estimates construction uses the height lower bound general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/HeightLowerBoundGeneral.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/HeightLowerBoundGeneral.lean#L15-L16

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_70.hex_4c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_HeightG
import Definitions.hex_9c.hex_cf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_VolumeEstimateHypotheses
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_36.hex_a6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_HeightAddLogNonneg
import Definitions.hex_f7.hex_e6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsShortSectionCoverHeight
import Definitions.hex_c9.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_GeometricOfHyp
import Definitions.hex_10.hex_fa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RefinedSumWeightOfSizeLe
import Definitions.hex_b2.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsSectionBoundedByBergmanKernel
import Definitions.hex_9b.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_HeightLowerBoundGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
open SelfIntersectionVolumeEstimates
set_option maxHeartbeats 1000000

theorem SelfIntersectionVolumeEstimates.height_lower_bound_general : _root_.SelfIntersectionVolumeEstimates.VolumeEstimateHypotheses → GlobalTheory.CovTop.HypothesesX → GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.HSCore.Quoted → _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → GlobalTheory.CovHt.HypothesesH → GlobalTheory.CompanionTheory.Ar.Plug.DeepStR → DeepGood → Size → Deg → FlatDeg → Height := by sorry
