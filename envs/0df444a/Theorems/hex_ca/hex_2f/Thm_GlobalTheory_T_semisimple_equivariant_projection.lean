-- Prove2me | Theorems.hex_ca.hex_2f.Thm_GlobalTheory_T_semisimple_equivariant_projection
-- name    : GlobalTheory.T.semisimple_equivariant_projection
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:48.717945+00:00
-- url     : https://prove2.me/theorems/ca2f3cc5-0292-4058-9db3-42870b5efd78
-- title:
--   T: semisimple equivariant projection
-- statement:
--   The T construction uses the semisimple equivariant projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjectionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjectionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjection
import Mathlib
import Definitions.hex_f1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semisimple_equivariant_projection : ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M], IsSemisimpleModule R M → ∀ x₀ : M, ∃ P : M →ₗ[R] M, P x₀ = x₀ ∧ (∀ v, P (P v) = P v) ∧ (∀ g : M →ₗ[R] M, ∀ v, P (g v) = g (P v)) ∧ ∀ (W : Submodule R M), x₀ ∈ W → ∀ a : R, (∀ u ∈ W, a • u = 0) → ∀ v, a • P v = 0 := by sorry
