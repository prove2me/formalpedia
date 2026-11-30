-- Prove2me | Theorems.hex_b1.hex_f1.Thm_UpperTheory_ConvolutionTheory_K_autOrder
-- name    : UpperTheory.ConvolutionTheory.K.autOrder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:40.953393+00:00
-- url     : https://prove2.me/theorems/b1f14a55-3565-5a63-9a09-4883c7dcf725
-- title:
--   K: aut Order
-- statement:
--   The K construction uses the aut Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AutOrder.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/AutOrder.lean#L3-L15

import Mathlib
import Definitions.hex_59.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AutOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.ConvolutionTheory.K.autOrder :
    ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃+* K), ∃ m : ℕ, 0 < m ∧ σ ^ m = 1 := by sorry
