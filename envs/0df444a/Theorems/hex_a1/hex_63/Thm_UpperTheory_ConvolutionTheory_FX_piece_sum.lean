-- Prove2me | Theorems.hex_a1.hex_63.Thm_UpperTheory_ConvolutionTheory_FX_piece_sum
-- name    : UpperTheory.ConvolutionTheory.FX.piece_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:33:41.484284+00:00
-- url     : https://prove2.me/theorems/a163ea86-a195-5c42-b74d-69be64843966
-- title:
--   FX: piece sum
-- statement:
--   The FX construction uses the piece sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/HasSumSingle.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/HasSumSingle.lean#L34-L52

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceAdd
import Definitions.hex_f4.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_HasSumSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.piece_sum :
    ∀ (ι : Type) [Fintype ι] (f : EP ι) (Λ : ι → ℂ), HasSum (fun k => eval Λ (piece k f)) (ev Λ f) := by sorry
