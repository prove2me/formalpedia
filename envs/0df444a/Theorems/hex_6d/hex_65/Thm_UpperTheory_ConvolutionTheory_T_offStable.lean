-- Prove2me | Theorems.hex_6d.hex_65.Thm_UpperTheory_ConvolutionTheory_T_offStable
-- name    : UpperTheory.ConvolutionTheory.T.offStable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:42:47.961501+00:00
-- url     : https://prove2.me/theorems/6d65acd7-b764-5f71-b3cf-5473d29a7b07
-- title:
--   T: off Stable
-- statement:
--   The T construction uses the off Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/OffStable.lean#L99-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/OffStable.lean#L99-L121

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_56.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_OffStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.T.offStable :
    UpperTheory.ConvolutionTheory.T.OffStable := by sorry
