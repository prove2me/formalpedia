-- Prove2me | Theorems.hex_b2.hex_5d.Thm_GlobalTheory_adicCompletion_tensor_ker_finite
-- name    : GlobalTheory.adicCompletion_tensor_ker_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:01.904493+00:00
-- url     : https://prove2.me/theorems/b25dd65a-5593-5917-bbf7-56c1496f2e13
-- title:
--   Global Theory: adic Completion tensor ker finite
-- statement:
--   The Global Theory construction uses the adic Completion tensor ker finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionFlatKernelFinite.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionFlatKernelFinite.lean#L6-L43

import Mathlib
import Definitions.hex_ea.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.adicCompletion_tensor_ker_finite : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat A M →
  Module.Projective (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  ∀ (n : ℕ) (π : (Fin n → A) →ₗ[A] M), Function.Surjective π →
  Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) (LinearMap.ker π)) := by sorry
