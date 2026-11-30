-- Prove2me | Theorems.hex_87.hex_3c.Thm_GlobalTheory_idempotent_matrix_split_of_isLocalRing
-- name    : GlobalTheory.idempotent_matrix_split_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:11.531986+00:00
-- url     : https://prove2.me/theorems/873c9942-a506-5596-a49b-1d40bd7d1fe4
-- title:
--   Global Theory: idempotent matrix split of is Local Ring
-- statement:
--   The Global Theory construction uses the idempotent matrix split of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentMatrixLocalSplit.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentMatrixLocalSplit.lean#L7-L48

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_f7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory

theorem GlobalTheory.idempotent_matrix_split_of_isLocalRing (A : Type) [CommRing A] [IsLocalRing A] (h : ℕ)
    (X : Matrix (Fin h) (Fin h) A) : X * X = X → ∃ (n : ℕ) (i : Matrix (Fin h) (Fin n) A)
      (q : Matrix (Fin n) (Fin h) A), q * i = 1 ∧ i * q = X ∧ X.trace = n := by sorry
