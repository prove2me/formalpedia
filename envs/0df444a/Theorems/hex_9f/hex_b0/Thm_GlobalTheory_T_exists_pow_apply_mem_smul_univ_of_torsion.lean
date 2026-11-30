-- Prove2me | Theorems.hex_9f.hex_b0.Thm_GlobalTheory_T_exists_pow_apply_mem_smul_univ_of_torsion
-- name    : GlobalTheory.T.exists_pow_apply_mem_smul_univ_of_torsion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:20:59.846987+00:00
-- url     : https://prove2.me/theorems/9fb0dcf6-d2f5-4f30-b4a3-c36e4a777ece
-- title:
--   T: exists pow apply mem smul univ of torsion
-- statement:
--   The T construction uses the exists pow apply mem smul univ of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMapsTorsionIntoSmulTopStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMapsTorsionIntoSmulTopStatement.lean#L5-L6

import Mathlib
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMapsTorsionIntoSmulTop
import Mathlib
import Definitions.hex_ba.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMapsTorsionIntoSmulTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_apply_mem_smul_univ_of_torsion : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (M : Type) [AddCommGroup M] [Module R M] (I J : Ideal R) (f : M →ₗ[R] M) (m : ℕ), I.IsMaximal → J ≠ ⊥ → (∀ x, (f ^ m) x ∈ I • (⊤ : Submodule R M)) → ∃ j : ℕ, ∀ y : M, (∀ a ∈ I, a • y ∈ J • (⊤ : Submodule R M)) → (f ^ j) y ∈ J • (⊤ : Submodule R M) := by sorry
