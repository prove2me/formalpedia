-- Prove2me | Theorems.hex_c9.hex_0a.Thm_UpperTheory_ConvolutionTheory_Ci_killEx
-- name    : UpperTheory.ConvolutionTheory.Ci.killEx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:46:43.610055+00:00
-- url     : https://prove2.me/theorems/c90a79a0-c624-5a25-a559-0df9b787f0f4
-- title:
--   Ci: kill Ex
-- statement:
--   The Ci construction uses the kill Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/KillEx.lean#L283-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/KillEx.lean#L283-L286

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_d9.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_KillLiftSingle
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
import Definitions.hex_97.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Points
import Definitions.hex_9d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PermOf
import Definitions.hex_8e.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_KillEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
noncomputable section

theorem UpperTheory.ConvolutionTheory.Ci.killEx :
    ParEx → KillEx := by sorry
