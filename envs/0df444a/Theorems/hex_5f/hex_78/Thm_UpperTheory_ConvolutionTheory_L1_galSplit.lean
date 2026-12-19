-- Prove2me | Theorems.hex_5f.hex_78.Thm_UpperTheory_ConvolutionTheory_L1_galSplit
-- name    : UpperTheory.ConvolutionTheory.L1.galSplit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:47:41.72261+00:00
-- url     : https://prove2.me/theorems/5f78855c-5f23-5e19-a638-87dc57adb8e4
-- title:
--   L1: gal Split
-- statement:
--   The L1 construction uses the gal Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/GalSplit.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/GalSplit.lean#L112-L125

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_1e.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DeterminantNonzero
import Definitions.hex_b5.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open UpperTheory.ConvolutionTheory.L1

theorem UpperTheory.ConvolutionTheory.L1.galSplit :
    UpperTheory.ConvolutionTheory.L1.GalSplit := by sorry
