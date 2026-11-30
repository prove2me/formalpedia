-- Prove2me | Theorems.hex_6e.hex_91.Thm_GlobalTheory_T_nonempty_algEquiv_matrix_of_isAzumaya_of_full_idempotent
-- name    : GlobalTheory.T.nonempty_algEquiv_matrix_of_isAzumaya_of_full_idempotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:04.677732+00:00
-- url     : https://prove2.me/theorems/6e917ba9-3056-53a7-897d-8a2b19fc03a9
-- title:
--   T: nonempty alg Equiv matrix of is Azumaya of full idempotent
-- statement:
--   The T construction uses the nonempty alg Equiv matrix of is Azumaya of full idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotent
import Mathlib
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_algEquiv_matrix_of_isAzumaya_of_full_idempotent : ∀ (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ] (n : ℕ), Module.finrank A Λ = n ^ 2 → ∀ e : Λ, IsIdempotentElem e → (∀ y : Λ, ∃ c : A, e * y * e = c • e) → (∃ (N : ℕ) (a b : Fin N → Λ), ∑ i, a i * e * b i = 1) → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by sorry
