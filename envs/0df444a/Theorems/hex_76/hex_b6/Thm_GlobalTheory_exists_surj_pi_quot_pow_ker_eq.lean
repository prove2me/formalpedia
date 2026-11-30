-- Prove2me | Theorems.hex_76.hex_b6.Thm_GlobalTheory_exists_surj_pi_quot_pow_ker_eq
-- name    : GlobalTheory.exists_surj_pi_quot_pow_ker_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:28.709883+00:00
-- url     : https://prove2.me/theorems/76b6e919-3d85-4385-a918-a094463fa678
-- title:
--   Global Theory: exists surj pi quot pow ker eq
-- statement:
--   The Global Theory construction uses the exists surj pi quot pow ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSurjPiQuotPowKerEq.lean#L7-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSurjPiQuotPowKerEq.lean#L7-L56

import Mathlib
import Definitions.hex_56.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_surj_pi_quot_pow_ker_eq {A M : Type} [CommRing A] [IsDedekindDomain A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] (P : Ideal A) :
    P.IsMaximal → ∀ (r d : ℕ), Module.finrank A M = d →
      ∃ g : M →ₗ[A] (Fin d → A ⧸ P ^ r), Function.Surjective g ∧
        ∀ x, g x = 0 ↔ x ∈ (P ^ r) • (⊤ : Submodule A M) := by sorry
