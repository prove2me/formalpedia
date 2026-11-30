-- Prove2me | Theorems.hex_97.hex_2f.Thm_UpperTheory_ConvolutionTheory_D_nmInt
-- name    : UpperTheory.ConvolutionTheory.D.nmInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:21:00.064386+00:00
-- url     : https://prove2.me/theorems/972f4c7f-895a-5fa2-8f87-2935386ec304
-- title:
--   D: nm Int
-- statement:
--   The D construction uses the nm Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/PowComp.lean#L56-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/PowComp.lean#L56-L80

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
import Definitions.hex_91.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmCent
import Definitions.hex_97.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_PowComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.D.nmInt :
    UpperTheory.ConvolutionTheory.D.NmInt := by sorry
