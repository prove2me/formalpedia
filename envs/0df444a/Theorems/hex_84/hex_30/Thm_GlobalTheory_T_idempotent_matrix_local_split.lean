-- Prove2me | Theorems.hex_84.hex_30.Thm_GlobalTheory_T_idempotent_matrix_local_split
-- name    : GlobalTheory.T.idempotent_matrix_local_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:35.678027+00:00
-- url     : https://prove2.me/theorems/8430ad2e-1ef1-425a-ae91-323622c4c39b
-- title:
--   T: idempotent matrix local split
-- statement:
--   The T construction uses the idempotent matrix local split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentMatrixLocalSplitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentMatrixLocalSplitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplit
import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idempotent_matrix_local_split : ∀ (A : Type) [CommRing A] [IsLocalRing A] (h : ℕ) (X : Matrix (Fin h) (Fin h) A), X * X = X → ∃ (n : ℕ) (i : Matrix (Fin h) (Fin n) A) (q : Matrix (Fin n) (Fin h) A), q * i = 1 ∧ i * q = X ∧ X.trace = n := by sorry
