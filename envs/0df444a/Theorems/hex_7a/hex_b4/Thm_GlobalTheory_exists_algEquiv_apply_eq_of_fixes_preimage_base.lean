-- Prove2me | Theorems.hex_7a.hex_b4.Thm_GlobalTheory_exists_algEquiv_apply_eq_of_fixes_preimage_base
-- name    : GlobalTheory.exists_algEquiv_apply_eq_of_fixes_preimage_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:26.802824+00:00
-- url     : https://prove2.me/theorems/7ab42c7f-b4d8-4749-b35c-f5a664b66139
-- title:
--   Global Theory: exists alg Equiv apply eq of fixes preimage base
-- statement:
--   The Global Theory construction uses the exists alg Equiv apply eq of fixes preimage base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphismOnExtensionPointwise.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphismOnExtensionPointwise.lean#L8-L60

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismOnExtensionPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.exists_algEquiv_apply_eq_of_fixes_preimage_base :
    ∀ (Ω L K : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Field L] [IsAlgClosed L] [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (j : Ω →+* L) (s : Ω ≃ₐ[ℚ] Ω), (∀ a : Ω, j a ∈ Set.range (algebraMap K L) → s a = a) → ∀ x : Ω, ∃ g : L ≃ₐ[K] L, g (j x) = j (s x) := by sorry
