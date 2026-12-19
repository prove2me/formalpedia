-- Prove2me | Theorems.hex_55.hex_ab.Thm_UpperTheory_ConvolutionTheory_L1_finSplit
-- name    : UpperTheory.ConvolutionTheory.L1.finSplit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:42:47.970706+00:00
-- url     : https://prove2.me/theorems/55abf7c8-15a6-56ea-a2af-8cc8e471ebdb
-- title:
--   L1: fin Split
-- statement:
--   The L1 construction uses the fin Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/FinSplit.lean#L65-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/FinSplit.lean#L65-L133

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_b5.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GalSplit
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.L1.finSplit :
    UpperTheory.ConvolutionTheory.L1.FinSplit := by sorry
