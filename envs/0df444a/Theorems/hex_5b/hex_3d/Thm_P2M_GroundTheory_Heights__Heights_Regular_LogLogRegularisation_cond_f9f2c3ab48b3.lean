-- Prove2me | Theorems.hex_5b.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
-- name    : P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:15:14.834234+00:00
-- url     : https://prove2.me/theorems/5b3dd1ee-1af2-474a-9408-5814e8beab40
-- title:
--   P2 M Ground Theory Heights  Heights Regular Log Log Regularisation cond f9f2c3ab48b3: P2 M Ground Theory Heights  Heights Regular Log Log Regularisation cond f9f2c3ab48b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Log Log Regularisation cond f9f2c3ab48b3 construction uses the P2 M Ground Theory Heights  Heights Regular Log Log Regularisation cond f9f2c3ab48b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/Assembly.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/Assembly.lean#L43-L47

import Mathlib
import Definitions.hex_48.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMaxOscillation
import Definitions.hex_4c.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMollifierLowerBound
import Definitions.hex_0f.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartComparison
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_e0.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ChartFun
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_51.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PExpExtension
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_98.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PKernelPositive
import Definitions.hex_61.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PImTauBounds
import Definitions.hex_38.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PHodgeDerivative
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_ef.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryDeriv
import Definitions.hex_f8.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PMatrixDetDeriv
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_54.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PLogDetGramDeriv
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular

theorem P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3 (hLow : PolyMaxLowerBound.Statement) (hTP : TruncPsh.Statement)
    (hTT : TruncTransfer.Statement) (hMNS : MollifiedNearSmooth.Statement)
    (hCMB : ChartMollifiedBounds.Statement) : LogLogRegularisation.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«LogLogRegularisation».«cond» := P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_cond_f9f2c3ab48b3
