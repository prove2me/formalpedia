-- Prove2me | Theorems.hex_6f.hex_b4.Thm_UpperTheory_ConvolutionTheory_FX_gen_pieces
-- name    : UpperTheory.ConvolutionTheory.FX.gen_pieces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:16.200328+00:00
-- url     : https://prove2.me/theorems/6fb49e81-1a7d-554f-b03a-39bcf3a65e5c
-- title:
--   FX: gen pieces
-- statement:
--   The FX construction uses the gen pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/GenPieces.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/GenPieces.lean#L10-L29

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_6e.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_CoeffL1NormNonneg
import Definitions.hex_37.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceHom
import Definitions.hex_16.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_IntMvPolynomialCoeffAbsSumAddLe
import Definitions.hex_3f.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AevalSingleZero
import Definitions.hex_34.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.gen_pieces :
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (n : ℕ) (f : EP (τ × Fin n)), (∀ w : τ → Equiv.Perm (Fin n), ren (fun ti : τ × Fin n => (ti.1, w ti.1 ti.2)) f = f) → ∃ (K : ℝ) (G : ℕ → MvPolynomial (τ × Fin n) ℂ), ∀ k, aeval blockE (G k) = piece k f ∧ (G k).totalDegree ≤ k ∧ _root_.PositivityTheory.Rg.Fx.l1 (G k) ≤ K ^ (k + 1) / k.factorial := by sorry
