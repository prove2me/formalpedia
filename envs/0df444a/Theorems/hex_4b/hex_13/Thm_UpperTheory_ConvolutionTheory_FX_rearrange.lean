-- Prove2me | Theorems.hex_4b.hex_13.Thm_UpperTheory_ConvolutionTheory_FX_rearrange
-- name    : UpperTheory.ConvolutionTheory.FX.rearrange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:06.700128+00:00
-- url     : https://prove2.me/theorems/4b135905-3171-52ab-bd99-d91e5aeb0694
-- title:
--   FX: rearrange
-- statement:
--   The FX construction uses the rearrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/LiftSingle.lean#L55-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/LiftSingle.lean#L55-L110

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceAdd
import Definitions.hex_9d.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.rearrange :
    PositivityTheory.Rg.Fx.Rearrange := by sorry
