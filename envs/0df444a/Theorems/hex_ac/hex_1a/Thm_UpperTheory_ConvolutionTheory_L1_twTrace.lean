-- Prove2me | Theorems.hex_ac.hex_1a.Thm_UpperTheory_ConvolutionTheory_L1_twTrace
-- name    : UpperTheory.ConvolutionTheory.L1.twTrace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:44.944581+00:00
-- url     : https://prove2.me/theorems/ac1affd9-c76a-528f-a8a5-73a43b092c6b
-- title:
--   L1: tw Trace
-- statement:
--   The L1 construction uses the tw Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwTrace.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TwTrace.lean#L44-L53

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_DiagOnly
import Definitions.hex_de.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointTrace
import Definitions.hex_90.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.L1.twTrace :
    UpperTheory.ConvolutionTheory.L1.TwTrace := by sorry
