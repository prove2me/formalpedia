-- Prove2me | Theorems.hex_9a.hex_80.Thm_UpperTheory_ConvolutionTheory_C_eigSplit
-- name    : UpperTheory.ConvolutionTheory.C.eigSplit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:25.483948+00:00
-- url     : https://prove2.me/theorems/9a80f631-9c8b-566c-81df-8afafc2f9f67
-- title:
--   C: eig Split
-- statement:
--   The C construction uses the eig Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/EigSplit.lean#L12-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/EigSplit.lean#L12-L55

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_52.hex_b9.Def_Development_AutomorphicArithmetic_TwistedTraces_CfcApplyOfEigenvector
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicArithmetic_TwistedTraces_EigInFiniteAboveOfIsCompactOperator
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsHilbertBasisPrjEigenvectorsOfIsCompactOper
import Definitions.hex_e1.hex_c9.Def_Development_AutomorphicArithmetic_TwistedTraces_NormTraceCompLeMulTraceNorm
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnSubSumEqTraceCompCompression
import Definitions.hex_7c.hex_5a.Def_Development_AutomorphicArithmetic_TwistedTraces_PrjEigInOfEigenvectorPrj
import Definitions.hex_49.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.ConvolutionTheory.C.eigSplit :
    UpperTheory.ConvolutionTheory.C.EigSplit := by sorry
