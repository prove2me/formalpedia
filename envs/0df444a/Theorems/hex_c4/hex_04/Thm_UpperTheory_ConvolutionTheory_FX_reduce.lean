-- Prove2me | Theorems.hex_c4.hex_04.Thm_UpperTheory_ConvolutionTheory_FX_reduce
-- name    : UpperTheory.ConvolutionTheory.FX.reduce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:59:03.710722+00:00
-- url     : https://prove2.me/theorems/c404d019-1f44-527b-bf81-90d02b4cb4b2
-- title:
--   FX: reduce
-- statement:
--   The FX construction uses the reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Reduce.lean#L151-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Reduce.lean#L151-L174

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
import Definitions.hex_15.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Reduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.reduce :
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (n : ℕ), ∃ K : ℝ, 1 ≤ K ∧ ∀ α : τ × Fin n →₀ ℕ, ∃ G : (τ × Fin n → Fin n) → MvPolynomial (τ × Fin n) ℂ, (monomial α (1 : ℂ) = ∑ β, aeval blockE (G β) * ∏ u, X u ^ (β u : ℕ)) ∧ ∑ β, _root_.PositivityTheory.Rg.Fx.l1 (G β) ≤ K ^ α.degree ∧ ∀ β, (G β).totalDegree ≤ α.degree := by sorry
