-- Prove2me | Theorems.hex_c4.hex_7d.Thm_UpperTheory_ConvolutionTheory_FX_perm_of_esymm
-- name    : UpperTheory.ConvolutionTheory.FX.perm_of_esymm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:46.765338+00:00
-- url     : https://prove2.me/theorems/c47d9ba8-28b4-425a-864c-4fa4655cd504
-- title:
--   FX: perm of esymm
-- statement:
--   The FX construction uses the perm of esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PermOf.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PermOf.lean#L30-L60

import Mathlib
import Definitions.hex_9d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PermOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.perm_of_esymm :
    ∀ (n : ℕ) (x y : Fin n → ℂ), (∀ i : Fin n, eval x (esymm (Fin n) ℂ (i + 1)) = eval y (esymm (Fin n) ℂ (i + 1))) ↔ ∃ w : Equiv.Perm (Fin n), y = x ∘ w := by sorry
