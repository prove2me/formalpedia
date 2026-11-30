-- Prove2me | Theorems.hex_6e.hex_be.Thm_GlobalTheory_T_finrank_inf_ker_add_one_of_exists_ne_zero
-- name    : GlobalTheory.T.finrank_inf_ker_add_one_of_exists_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:03.333272+00:00
-- url     : https://prove2.me/theorems/6ebe8e19-751f-504a-9920-348e22e1679b
-- title:
--   T: finrank inf ker add one of exists ne zero
-- statement:
--   The T construction uses the finrank inf ker add one of exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfKerAddOneOfNeZeroStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfKerAddOneOfNeZeroStatement.lean#L5-L6

import Mathlib
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZero
import Mathlib
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_inf_ker_add_one_of_exists_ne_zero : ∀ (K : Type) [Field K] (r : ℕ) (V : Submodule K (Fin r → K)) (f : (Fin r → K) →ₗ[K] K), (∃ v ∈ V, f v ≠ 0) → Module.finrank K (V ⊓ LinearMap.ker f : Submodule K (Fin r → K)) + 1 = Module.finrank K V := by sorry
