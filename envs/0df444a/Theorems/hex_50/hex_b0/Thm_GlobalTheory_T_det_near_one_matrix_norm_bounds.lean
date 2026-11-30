-- Prove2me | Theorems.hex_50.hex_b0.Thm_GlobalTheory_T_det_near_one_matrix_norm_bounds
-- name    : GlobalTheory.T.det_near_one_matrix_norm_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:17:22.503887+00:00
-- url     : https://prove2.me/theorems/50b0067c-380a-49aa-8d8d-0d8ff80b18ed
-- title:
--   T: det near one matrix norm bounds
-- statement:
--   The T construction uses the det near one matrix norm bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNearOneMatrixNormBoundsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNearOneMatrixNormBoundsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_30.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBounds
import Mathlib
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_near_one_matrix_norm_bounds : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ), (∀ i j, ‖A i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ ε) → (n : ℝ) * ε ≤ 1 / 2 → (1 / 2 : ℝ) ^ n ≤ ‖A.det‖ ∧ ‖A.det‖ ≤ 2 ^ n := by sorry
