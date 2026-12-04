-- Prove2me | Theorems.hex_d2.hex_7e.Thm_GlobalTheory_T_exists_idempotent_nilpotent_complement_of_perfect
-- name    : GlobalTheory.T.exists_idempotent_nilpotent_complement_of_perfect
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:38:49.968121+00:00
-- url     : https://prove2.me/theorems/d27eed21-d121-55b7-9f19-0e03337c5141
-- title:
--   T: exists idempotent nilpotent complement of perfect
-- statement:
--   The T construction uses the exists idempotent nilpotent complement of perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectIdempotentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPerfectIdempotentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ea.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotent
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_idempotent_nilpotent_complement_of_perfect : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), ∃ e : G ⟶ G, e ≫ e = e ∧ (∀ (n : ℕ) (a : G.A n), IsNilpotent (a - e.app n a)) ∧ ∀ (n : ℕ) (a : G.A n), IsNilpotent (e.app n a) → e.app n a = 0 := by sorry
