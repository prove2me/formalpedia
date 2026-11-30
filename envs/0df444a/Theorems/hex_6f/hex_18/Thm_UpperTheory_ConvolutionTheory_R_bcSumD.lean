-- Prove2me | Theorems.hex_6f.hex_18.Thm_UpperTheory_ConvolutionTheory_R_bcSumD
-- name    : UpperTheory.ConvolutionTheory.R.bcSumD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:08.457916+00:00
-- url     : https://prove2.me/theorems/6f182e34-2a2e-557e-9d1e-297177986b2b
-- title:
--   R: bc Sum D
-- statement:
--   The R construction uses the bc Sum D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/BcSumD.lean#L31-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/BcSumD.lean#L31-L118

import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_1a.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_BcSumD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgJS
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
open Classical

theorem UpperTheory.ConvolutionTheory.R.bcSumD (l : ℕ) (W W' : Type) (q : W → ℕ) (q' : W' → ℕ) (u : W' → W) (f : W' → ℕ) (c : W → ℂ) (hl : 1 ≤ l)
    (hq : ∀ v, 1 ≤ q v) (hC : Cover l q q' u f c) (A B A' B' : Type) [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (α : W → A → ℂ) (β : W → B → ℂ) (ξ : W' → A' → ℂ) (ζ : W' → B' → ℂ) (s : ℂ)
    (hξ : ∀ w (k : ℕ), ∑ a, ξ w a ^ k = ∑ a, α (u w) a ^ (f w * k)) (hζ : ∀ w (k : ℕ), ∑ b, ζ w b ^ k = ∑ b, β (u w) b ^ (f w * k))
    (hs : Summable fun p => ‖lterm q α β s p‖) : (Summable fun p => ‖lterm q' ξ ζ s p‖) ∧
      ∑' p, lterm q' ξ ζ s p = ∑ j ∈ Finset.range l, ∑' p, lterm q α (fun v b => β v b * c v ^ j) s p := by sorry
