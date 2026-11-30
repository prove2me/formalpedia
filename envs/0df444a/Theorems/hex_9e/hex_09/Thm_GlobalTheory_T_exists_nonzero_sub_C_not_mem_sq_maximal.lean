-- Prove2me | Theorems.hex_9e.hex_09.Thm_GlobalTheory_T_exists_nonzero_sub_C_not_mem_sq_maximal
-- name    : GlobalTheory.T.exists_nonzero_sub_C_not_mem_sq_maximal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:08.165507+00:00
-- url     : https://prove2.me/theorems/9e09afb6-5285-41a8-bd47-6470a77fccd9
-- title:
--   T: exists nonzero sub C not mem sq maximal
-- statement:
--   The T construction uses the exists nonzero sub C not mem sq maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedFibresAlmostAllStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedFibresAlmostAllStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAll
import Definitions.hex_ed.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonzero_sub_C_not_mem_sq_maximal : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A], ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → algebraMap k[X] A (X - C α) ∉ Q ^ 2 := by sorry
