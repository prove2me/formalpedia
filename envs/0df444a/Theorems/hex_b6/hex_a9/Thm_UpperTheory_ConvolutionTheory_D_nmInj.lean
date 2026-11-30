-- Prove2me | Theorems.hex_b6.hex_a9.Thm_UpperTheory_ConvolutionTheory_D_nmInj
-- name    : UpperTheory.ConvolutionTheory.D.nmInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:20.918628+00:00
-- url     : https://prove2.me/theorems/b6a97a6b-3778-50a5-b629-9cdd7f582278
-- title:
--   D: nm Inj
-- statement:
--   The D construction uses the nm Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/SeparableOfMap.lean#L119-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/SeparableOfMap.lean#L119-L183

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
import Definitions.hex_95.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_RepNmSucc
import Definitions.hex_a5.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ExistsNotMem
import Definitions.hex_09.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_SeparableOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.D

theorem UpperTheory.ConvolutionTheory.D.nmInj : NmInj := by sorry
