-- Prove2me | Theorems.hex_db.hex_1d.Thm_GlobalTheory_eq_zero_of_scaled_along_perm
-- name    : GlobalTheory.eq_zero_of_scaled_along_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:22.194428+00:00
-- url     : https://prove2.me/theorems/db1d8434-5608-56b7-97f8-83888250e0e3
-- title:
--   Global Theory: eq zero of scaled along perm
-- statement:
--   The Global Theory construction uses the eq zero of scaled along perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfScaledAlongPerm.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfScaledAlongPerm.lean#L5-L20

import Mathlib
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.eq_zero_of_scaled_along_perm : ∀ (ι : Type) [Fintype ι] (φ : Equiv.Perm ι) (p : ℕ) (h : ι → ℤ), 2 ≤ p → (∀ σ, h (φ σ) = p * h σ) → ∀ σ, h σ = 0 := by sorry
