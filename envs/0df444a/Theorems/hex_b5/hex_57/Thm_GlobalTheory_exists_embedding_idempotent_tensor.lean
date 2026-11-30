-- Prove2me | Theorems.hex_b5.hex_57.Thm_GlobalTheory_exists_embedding_idempotent_tensor
-- name    : GlobalTheory.exists_embedding_idempotent_tensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:12:21.720093+00:00
-- url     : https://prove2.me/theorems/b5578a8f-dfc5-4ad9-b692-e400cec0f89a
-- title:
--   Global Theory: exists embedding idempotent tensor
-- statement:
--   The Global Theory construction uses the exists embedding idempotent tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEmbeddingIdempotentTensor.lean#L9-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEmbeddingIdempotentTensor.lean#L9-L61

import Mathlib
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbeddingIdempotentTensor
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
open TensorProduct

theorem GlobalTheory.exists_embedding_idempotent_tensor (F K L : Type) [Field F] [CharZero F] [Field K]
    [Field L] [Algebra F K] [Algebra F L] [FiniteDimensional F K] (τ : K →ₐ[F] L) :
    ∃ (m : ℕ) (c : Fin m → L) (k : Fin m → K), ∑ j, c j * τ (k j) = 1 ∧
      ∀ y : K, ∑ j, c j ⊗ₜ[F] (y * k j) = ∑ j, (τ y * c j) ⊗ₜ[F] k j := by sorry
