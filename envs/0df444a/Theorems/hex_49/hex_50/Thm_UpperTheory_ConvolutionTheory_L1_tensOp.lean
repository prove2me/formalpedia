-- Prove2me | Theorems.hex_49.hex_50.Thm_UpperTheory_ConvolutionTheory_L1_tensOp
-- name    : UpperTheory.ConvolutionTheory.L1.tensOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:46:35.870032+00:00
-- url     : https://prove2.me/theorems/49504dd6-6c62-5b98-9ed5-b18a3a081524
-- title:
--   L1: tens Op
-- statement:
--   The L1 construction uses the tens Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TensOp.lean#L111-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TensOp.lean#L111-L139

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_a3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.L1.tensOp :
    UpperTheory.ConvolutionTheory.L1.TensOp := by sorry
