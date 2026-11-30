-- Prove2me | Theorems.hex_bc.hex_5e.Thm_UpperTheory_eulerProduct_of_quotient_pushforward_support
-- name    : UpperTheory.eulerProduct_of_quotient_pushforward_support
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:07.532847+00:00
-- url     : https://prove2.me/theorems/bc5e6cfa-78ab-590b-90b1-dbbaf24a6e68
-- title:
--   Upper Theory: euler Product of quotient pushforward support
-- statement:
--   The Upper Theory construction uses the euler Product of quotient pushforward support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EulerProductOfQuotientPushforwardSupport.lean#L10-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/EulerProductOfQuotientPushforwardSupport.lean#L10-L72

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_bb.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_NormEx
import Definitions.hex_7e.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
import Definitions.hex_58.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotProd
import Definitions.hex_f1.hex_72.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotPi
import Definitions.hex_f8.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotLin
import Definitions.hex_84.hex_b5.Def_Development_AutomorphicArithmetic_AdelicQuotients_EulerProductOfQuotientPushforwardSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory

theorem UpperTheory.eulerProduct_of_quotient_pushforward_support :
    QPush → EulerSupp → Euler := by sorry
