-- Prove2me | Theorems.hex_b1.hex_88.Thm_UpperTheory_ConvolutionTheory_FX_piece_size
-- name    : UpperTheory.ConvolutionTheory.FX.piece_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:31:00.105196+00:00
-- url     : https://prove2.me/theorems/b18828b0-5f99-54af-aa40-c8a76ea405aa
-- title:
--   FX: piece size
-- statement:
--   The FX construction uses the piece size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/IntMvPolynomialCoeffAbsSumAddLe.lean#L30-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/IntMvPolynomialCoeffAbsSumAddLe.lean#L30-L82

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceAdd
import Definitions.hex_16.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_IntMvPolynomialCoeffAbsSumAddLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.piece_size :
    ∀ (ι : Type) [Fintype ι] (f : EP ι), ∃ K : ℝ, ∀ k, _root_.PositivityTheory.Rg.Fx.l1 (piece k f) ≤ K ^ (k + 1) / k.factorial := by sorry
