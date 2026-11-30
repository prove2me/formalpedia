-- Prove2me | Theorems.hex_8a.hex_e7.Thm_P2M_GlobalTheory_T_eq_zero_of_sum_mul_embeddings_eq_zero__48d854f0bbb4
-- name    : P2M_GlobalTheory_T_eq_zero_of_sum_mul_embeddings_eq_zero__48d854f0bbb4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:55.540878+00:00
-- url     : https://prove2.me/theorems/8ae7f0d5-8475-4681-9cdc-b94c1ca9fb35
-- title:
--   P2 M Global Theory T eq zero of sum mul embeddings eq zero  48d854f0bbb4: P2 M Global Theory T eq zero of sum mul embeddings eq zero  48d854f0bbb4
-- statement:
--   The P2 M Global Theory T eq zero of sum mul embeddings eq zero  48d854f0bbb4 construction uses the P2 M Global Theory T eq zero of sum mul embeddings eq zero  48d854f0bbb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfSumMulEmbeddingsEqZeroStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfSumMulEmbeddingsEqZeroStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumMulEmbeddingsEqZero
import Mathlib
import Definitions.hex_9e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumMulEmbeddingsEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_eq_zero_of_sum_mul_embeddings_eq_zero__48d854f0bbb4 : ∀ (F Ω L : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Field L] [Algebra F L] [FiniteDimensional F L] (m : ℕ) (e : Fin m → Ω), LinearIndependent F e → (∀ t, IsAlgebraic F (e t)) → ∀ a : Fin m → L, (∀ σ : L →ₐ[F] Ω, ∑ t, e t * σ (a t) = 0) → a = 0 := by sorry

alias «GlobalTheory».«T».«eq_zero_of_sum_mul_embeddings_eq_zero'» := P2M_GlobalTheory_T_eq_zero_of_sum_mul_embeddings_eq_zero__48d854f0bbb4
