-- Prove2me | Theorems.hex_b3.hex_18.Thm_GlobalTheory_T_mulP_mem_sq_counit_ker
-- name    : GlobalTheory.T.mulP_mem_sq_counit_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T07:48:00.9408+00:00
-- url     : https://prove2.me/theorems/b318b0e7-9479-4195-b290-4bae04a75513
-- title:
--   T: mul P mem sq counit ker
-- statement:
--   The T construction uses the mul P mem sq counit ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPMemSqCounitKerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPMemSqCounitKerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPMemSqCounitKer
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_b0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPMemSqCounitKerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mulP_mem_sq_counit_ker : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O], (p : O) ≠ 0 → ¬IsUnit (p : O) → (∀ a : O, ∃ b : O, b ^ p = a) → ∀ (G : GlobalTheory.PDivGroup p O) (n : ℕ) (b : G.A n), G.mulP n b ∈ RingHom.ker (Bialgebra.counitAlgHom O (G.A (n + 1))) ^ 2 → b ∈ RingHom.ker (Bialgebra.counitAlgHom O (G.A n)) ^ 2 := by sorry
