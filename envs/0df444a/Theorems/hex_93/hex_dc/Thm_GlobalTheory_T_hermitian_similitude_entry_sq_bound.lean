-- Prove2me | Theorems.hex_93.hex_dc.Thm_GlobalTheory_T_hermitian_similitude_entry_sq_bound
-- name    : GlobalTheory.T.hermitian_similitude_entry_sq_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:27:20.820637+00:00
-- url     : https://prove2.me/theorems/93dccbe3-e3ec-4abc-82b1-a0df492cc7de
-- title:
--   T: hermitian similitude entry sq bound
-- statement:
--   The T construction uses the hermitian similitude entry sq bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSimilitudeEntrySqBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSimilitudeEntrySqBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSimilitudeEntrySqBound
import Mathlib
import Definitions.hex_2a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSimilitudeEntrySqBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_similitude_entry_sq_bound : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ), P.IsHermitian → (∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ P *ᵥ x).re) → ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 < s → Yᴴ * P * Y = (s : ℂ) • P → ∀ i j, ‖Y i j‖ ^ 2 ≤ K * s := by sorry
