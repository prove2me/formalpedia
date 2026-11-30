-- Prove2me | Theorems.hex_6e.hex_dc.Thm_GlobalTheory_RightInvCompl_exists_mul_eq_inclusion
-- name    : GlobalTheory.RightInvCompl.exists_mul_eq_inclusion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:44.929505+00:00
-- url     : https://prove2.me/theorems/6edcaf37-88dd-5f6b-a962-63caa9407b6f
-- title:
--   Right Inv Compl: exists mul eq inclusion
-- statement:
--   The Right Inv Compl construction uses the exists mul eq inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInverseCoordinateNormalForm.lean#L45-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInverseCoordinateNormalForm.lean#L45-L74

import Mathlib
import Definitions.hex_50.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.RightInvCompl

theorem GlobalTheory.RightInvCompl.exists_mul_eq_inclusion : ∀ (K : Type) [Field K] (N n : ℕ) (g : Matrix (Fin N) (Fin n) K) (c : Matrix (Fin n) (Fin N) K), g * c = 1 →
    N ≤ n ∧ ∃ M P : Matrix (Fin n) (Fin n) K, M * P = 1 ∧ P * M = 1 ∧ g * M = (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) := by sorry
