-- Prove2me | Theorems.hex_8f.hex_ef.Thm_PositivityTheory_ThKEst_CS_discrete
-- name    : PositivityTheory.ThKEst.CS.discrete
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:55:34.07734+00:00
-- url     : https://prove2.me/theorems/8fefe4d8-26af-5441-97ed-237c9975c860
-- title:
--   CS: discrete
-- statement:
--   The CS construction uses the discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefSumB.lean#L88-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefSumB.lean#L88-L105

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumA
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_d6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSubgroupCountableAndExistsStrictFundamen
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_31.hex_27.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefSumB
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.CS
variable (F : Type) [Field F] [NumberField F] (κ : Type)
variable {F κ}
variable [Fintype κ]

theorem PositivityTheory.ThKEst.CS.discrete : DiscreteTopology (ratH F κ).range := by sorry
