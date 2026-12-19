-- Prove2me | Theorems.hex_7f.hex_df.Thm_UpperTheory_ConvolutionTheory_Ci_ciOf
-- name    : UpperTheory.ConvolutionTheory.Ci.ciOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:47:56.812389+00:00
-- url     : https://prove2.me/theorems/7fdfb5c3-63bc-5ad3-abf6-0a5146fa913d
-- title:
--   Ci: ci Of
-- statement:
--   The Ci construction uses the ci Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/TrOnBot.lean#L207-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/TrOnBot.lean#L207-L354

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_9b.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PowLeExpEventually
import Definitions.hex_25.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Degree
import Definitions.hex_5d.hex_53.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_AbsDAtTop
import Definitions.hex_7a.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_SideEst
import Definitions.hex_d7.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TotalDegreeAevalLe
import Definitions.hex_75.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TrOnBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
set_option maxHeartbeats 1600000

theorem UpperTheory.ConvolutionTheory.Ci.ciOf :
    TrExp → EvVal → ValBc → KillEx → KfBc → TruncSpec → SepPoly → OneSide → EvEx → Kill → CI := by sorry
