-- Prove2me | Theorems.hex_4f.hex_49.Thm_GlobalTheory_T_completion_flat_kernel_finite
-- name    : GlobalTheory.T.completion_flat_kernel_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:16:13.493537+00:00
-- url     : https://prove2.me/theorems/4f49144d-2c49-4fae-adcc-354db5f97077
-- title:
--   T: completion flat kernel finite
-- statement:
--   The T construction uses the completion flat kernel finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionFlatKernelFiniteStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionFlatKernelFiniteStatement.lean#L6-L11

import Mathlib
import Definitions.hex_ea.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFinite
import Mathlib
import Definitions.hex_73.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.completion_flat_kernel_finite : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat A M →
  Module.Projective (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  ∀ (n : ℕ) (π : (Fin n → A) →ₗ[A] M), Function.Surjective π →
  Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) (LinearMap.ker π)) := by sorry
