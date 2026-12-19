-- Prove2me | Theorems.hex_4a.hex_0a.Thm_UpperTheory_ConvolutionTheory_G2_matchSplit
-- name    : UpperTheory.ConvolutionTheory.G2.matchSplit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:56:15.022152+00:00
-- url     : https://prove2.me/theorems/4a0adf51-c8f3-5b3b-b581-a16a0c909995
-- title:
--   G2: match Split
-- statement:
--   The G2 construction uses the match Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/MatchSplit.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/MatchSplit.lean#L12-L21

import Definitions.hex_c8.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_StableBlock
import Definitions.hex_a3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatchesStatement
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlaceStatement
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_f0.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_MatchSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.ConvolutionTheory.G2.matchSplit : UpperTheory.V.Z.Tf.GlobalTraceComparison.MatchSplit := by sorry
