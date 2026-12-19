-- Prove2me | Theorems.hex_6d.hex_02.Thm_UpperTheory_ConvolutionTheory_L1_infSplit
-- name    : UpperTheory.ConvolutionTheory.L1.infSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:43:41.522371+00:00
-- url     : https://prove2.me/theorems/6d0233fd-2e94-53c4-8bfc-697a8b9fc986
-- title:
--   L1: inf Split
-- statement:
--   The L1 construction uses the inf Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/InfSplit.lean#L9-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/InfSplit.lean#L9-L51

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_b5.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GalSplit
import Definitions.hex_b2.hex_f8.Def_GroundTheory_GlobalFields_SemilocalAlgebras_InfiniteAdeleTopology
import Definitions.hex_b5.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_InfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Global.InfinitePlace
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.L1.infSplit :
    UpperTheory.ConvolutionTheory.L1.InfSplit := by sorry
