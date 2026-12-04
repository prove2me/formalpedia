-- Prove2me | Theorems.hex_7e.hex_7d.Thm_GlobalTheory_T_finrank_kernelIdeal_mul_of_idempotents
-- name    : GlobalTheory.T.finrank_kernelIdeal_mul_of_idempotents
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:41:39.338682+00:00
-- url     : https://prove2.me/theorems/7e7d5b49-52e1-5b89-bc5d-e2861421b4d0
-- title:
--   T: finrank kernel Ideal mul of idempotents
-- statement:
--   The T construction uses the finrank kernel Ideal mul of idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealMulOfIdempotentsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealMulOfIdempotentsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealMulOfIdempotents
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_c9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealMulOfIdempotentsStatement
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

theorem GlobalTheory.T.finrank_kernelIdeal_mul_of_idempotents : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : PDivGroup p k) (u v : G ⟶ G), u + v = 𝟙 G → u ≫ v = 0 → v ≫ u = 0 → ∀ n : ℕ, Module.finrank k (G.A n ⧸ kerIdeal (u.app n)) * Module.finrank k (G.A n ⧸ kerIdeal (v.app n)) = p ^ (n * G.height) := by sorry
