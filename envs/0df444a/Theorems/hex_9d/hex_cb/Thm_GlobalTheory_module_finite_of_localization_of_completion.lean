-- Prove2me | Theorems.hex_9d.hex_cb.Thm_GlobalTheory_module_finite_of_localization_of_completion
-- name    : GlobalTheory.module_finite_of_localization_of_completion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:26.975866+00:00
-- url     : https://prove2.me/theorems/9dcbf4a5-eddc-43f4-a570-71cd6d97a281
-- title:
--   Global Theory: module finite of localization of completion
-- statement:
--   The Global Theory construction uses the module finite of localization of completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletion.lean#L17-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocalizationAndCompletion.lean#L17-L109

import Mathlib
import Definitions.hex_ca.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletion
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

theorem GlobalTheory.module_finite_of_localization_of_completion (A : Type) [CommRing A] (f : A)
    (htor : ∀ (Q : Type) [AddCommGroup Q] [Module A Q], (∀ q : Q, ∃ k : ℕ, f ^ k • q = 0) →
      Subsingleton (TensorProduct A (AdicCompletion (Ideal.span {f}) A) Q) → Subsingleton Q)
    (N : Type) [AddCommGroup N] [Module A N]
    (hloc : Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) N))
    (hcomp : Module.Finite (AdicCompletion (Ideal.span {f}) A)
      (TensorProduct A (AdicCompletion (Ideal.span {f}) A) N)) :
    Module.Finite A N := by sorry
