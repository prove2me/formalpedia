-- Prove2me | Theorems.hex_9f.hex_9b.Thm_UpperTheory_ConvolutionTheory_D_nmPoly
-- name    : UpperTheory.ConvolutionTheory.D.nmPoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:32:55.703685+00:00
-- url     : https://prove2.me/theorems/9f9b376e-18b5-5362-9544-375771a2d5ca
-- title:
--   D: nm Poly
-- statement:
--   The D construction uses the nm Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmPoly.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NmPoly.lean#L39-L51

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NmPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain UpperTheory.ConvolutionTheory.D
open scoped TensorProduct

theorem UpperTheory.ConvolutionTheory.D.nmPoly :
    UpperTheory.ConvolutionTheory.D.NmPoly := by sorry
