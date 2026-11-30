-- Prove2me | Theorems.hex_8a.hex_1f.Thm_GlobalTheory_T_exists_subfield_adjoin_rootsOfUnity_embedding_complex
-- name    : GlobalTheory.T.exists_subfield_adjoin_rootsOfUnity_embedding_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:22:07.684644+00:00
-- url     : https://prove2.me/theorems/8a1f9018-7cd4-4138-b076-5e84a0e02455
-- title:
--   T: exists subfield adjoin roots Of Unity embedding complex
-- statement:
--   The T construction uses the exists subfield adjoin roots Of Unity embedding complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplexStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplexStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplex
import Mathlib
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_subfield_adjoin_rootsOfUnity_embedding_complex : ∀ {L0 K : Type} [Field L0] [Field K] (s : L0 →+* K) (t : L0 →+* ℂ) (Z : Set K), (∀ z ∈ Z, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) → ∃ (E : Subfield K) (j : E →+* ℂ), (∀ x, s x ∈ E) ∧ Z ⊆ E ∧ ∀ x (hx : s x ∈ E), j ⟨s x, hx⟩ = t x := by sorry
