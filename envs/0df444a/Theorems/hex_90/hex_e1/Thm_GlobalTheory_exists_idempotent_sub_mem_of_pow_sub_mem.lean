-- Prove2me | Theorems.hex_90.hex_e1.Thm_GlobalTheory_exists_idempotent_sub_mem_of_pow_sub_mem
-- name    : GlobalTheory.exists_idempotent_sub_mem_of_pow_sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:54.038674+00:00
-- url     : https://prove2.me/theorems/90e1d512-e4cd-4cf4-9e6b-7d5e2ce9e1de
-- title:
--   Global Theory: exists idempotent sub mem of pow sub mem
-- statement:
--   The Global Theory construction uses the exists idempotent sub mem of pow sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIdempotentSubMemOfPowSubMem.lean#L25-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIdempotentSubMemOfPowSubMem.lean#L25-L53

import Mathlib
import Definitions.hex_25.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSubMemOfPowSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_idempotent_sub_mem_of_pow_sub_mem (l : ℕ) [Fact l.Prime] {R : Type} [Ring R]
    [Algebra ℤ_[l] R] [Module.Finite ℤ_[l] R] (b : R) :
    ∃ E : R, E * E = E ∧ ∀ (M : Submodule ℤ_[l] R) (c : R),
      (∀ n : ℕ, b ^ (n + 1) - c ∈ M) → E - c ∈ M := by sorry
