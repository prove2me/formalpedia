-- Prove2me | Theorems.hex_ba.hex_12.Thm_GlobalTheory_flat_quot_of_flat_adicCompletion
-- name    : GlobalTheory.flat_quot_of_flat_adicCompletion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:54.532595+00:00
-- url     : https://prove2.me/theorems/ba12115f-e6ef-407d-9b24-e9034bfdbaa7
-- title:
--   Global Theory: flat quot of flat adic Completion
-- statement:
--   The Global Theory construction uses the flat quot of flat adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientFlatOfCompletionFlat.lean#L4-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientFlatOfCompletionFlat.lean#L4-L17

import Mathlib
import Definitions.hex_88.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct

theorem GlobalTheory.flat_quot_of_flat_adicCompletion : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) := by sorry
