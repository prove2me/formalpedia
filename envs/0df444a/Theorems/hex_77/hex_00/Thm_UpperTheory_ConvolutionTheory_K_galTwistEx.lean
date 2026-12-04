-- Prove2me | Theorems.hex_77.hex_00.Thm_UpperTheory_ConvolutionTheory_K_galTwistEx
-- name    : UpperTheory.ConvolutionTheory.K.galTwistEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:54.871566+00:00
-- url     : https://prove2.me/theorems/77007dee-6c72-5c3f-82de-f2b10569a4a8
-- title:
--   K: gal Twist Ex
-- statement:
--   The K construction uses the gal Twist Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistExAlt.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistExAlt.lean#L13-L24

import Definitions.hex_b6.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalEquiv
import Definitions.hex_1c.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalCusp
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwOpEx
import Definitions.hex_1d.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_PresOfOrder
import Definitions.hex_02.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdHeight
import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_50.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistExAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.galTwistEx :
    GalTwistEx := by sorry
