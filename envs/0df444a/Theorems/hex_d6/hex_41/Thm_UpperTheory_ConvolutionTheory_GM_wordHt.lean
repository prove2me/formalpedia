-- Prove2me | Theorems.hex_d6.hex_41.Thm_UpperTheory_ConvolutionTheory_GM_wordHt
-- name    : UpperTheory.ConvolutionTheory.GM.wordHt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:00:36.208759+00:00
-- url     : https://prove2.me/theorems/d64146e1-083b-5a28-a2c2-9ad7089d9280
-- title:
--   GM: word Ht
-- statement:
--   The GM construction uses the word Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/WordHt.lean#L13-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/WordHt.lean#L13-L53

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
import Definitions.hex_82.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HtCompact
import Definitions.hex_01.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ConvSpec
import Definitions.hex_a0.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_WordHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped Pointwise

theorem UpperTheory.ConvolutionTheory.GM.wordHt :
    WordHt := by sorry
