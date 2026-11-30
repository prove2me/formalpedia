-- Prove2me | Theorems.hex_8a.hex_56.Thm_UpperTheory_ConvolutionTheory_FX_two_node
-- name    : UpperTheory.ConvolutionTheory.FX.two_node
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:16.359585+00:00
-- url     : https://prove2.me/theorems/8a56da67-0652-48c9-bcdf-d96cede2c86e
-- title:
--   FX: two node
-- statement:
--   The FX construction uses the two node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/TwoNode.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/TwoNode.lean#L38-L70

import Mathlib
import Definitions.hex_5d.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_TwoNode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.two_node :
    ∀ (J : Type) [Fintype J] (x z : J → ℂ), Function.Injective (fun i => (x i, z i)) → ∃ (s₀ : ℕ) (K : ℝ), ∀ (c : J → ℂ) (ε : ℝ), (∀ s ≤ s₀, ∀ s' ≤ s₀, ‖∑ i, c i * x i ^ s * z i ^ s'‖ ≤ ε) → ∀ i, ‖c i‖ ≤ K * ε := by sorry
