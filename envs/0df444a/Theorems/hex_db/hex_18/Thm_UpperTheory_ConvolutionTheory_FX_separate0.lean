-- Prove2me | Theorems.hex_db.hex_18.Thm_UpperTheory_ConvolutionTheory_FX_separate0
-- name    : UpperTheory.ConvolutionTheory.FX.separate0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:44.181612+00:00
-- url     : https://prove2.me/theorems/db18b3fd-e939-5986-acfc-0178ab0f5616
-- title:
--   FX: separate0
-- statement:
--   The FX construction uses the separate0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/SepNodeQuad.lean#L35-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/SepNodeQuad.lean#L35-L81

import Mathlib
import Definitions.hex_5d.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_TwoNode
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
import Definitions.hex_9c.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SepNodeQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.separate0 :
    ∀ (η : ℝ), 0 < η → ∀ (I : Type) [Fintype I] (a : I → ℝ) (ζ : I → ℂ), (∀ i, η < a i) → (∀ i, ζ i ≠ 0) →
    Function.Injective (fun i => (a i, ζ i)) → ∃ (s₀ : ℕ) (K : ℝ), ∀ (m j : ℕ) (c : I → ℂ) (ε : ℝ),
    (∀ s ≤ s₀, ∀ s' ≤ s₀, ‖∑ i, c i * (((Polynomial.Chebyshev.T ℝ ((m + s : ℕ) : ℤ)).eval (2 * a i / η - 1) : ℝ) : ℂ) * ζ i ^ (j + s')‖ ≤ ε) →
    ∀ i, ‖c i‖ * (2 * a i / η - 1) ^ m * ‖ζ i‖ ^ j ≤ K * ε := by sorry
