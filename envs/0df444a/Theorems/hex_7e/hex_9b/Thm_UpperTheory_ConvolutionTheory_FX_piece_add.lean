-- Prove2me | Theorems.hex_7e.hex_9b.Thm_UpperTheory_ConvolutionTheory_FX_piece_add
-- name    : UpperTheory.ConvolutionTheory.FX.piece_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:21:22.617514+00:00
-- url     : https://prove2.me/theorems/7e9b4764-54ef-4819-9bda-6ab87ccf86fd
-- title:
--   FX: piece add
-- statement:
--   The FX construction uses the piece add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PieceAdd.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PieceAdd.lean#L6-L18

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.piece_add :
    ∀ (ι : Type) [Fintype ι] (k : ℕ), (∀ f g : EP ι, piece k (f + g) = piece k f + piece k g) ∧ piece k (0 : EP ι) = 0 ∧ ∀ (v : ι → ℝ) (p : MvPolynomial ι ℂ), piece k (AddMonoidAlgebra.single v p : EP ι) = ∑ b ∈ Finset.range (k + 1), homogeneousComponent (k - b) p * (C ((b.factorial : ℂ)⁻¹) * lin v ^ b) := by sorry
