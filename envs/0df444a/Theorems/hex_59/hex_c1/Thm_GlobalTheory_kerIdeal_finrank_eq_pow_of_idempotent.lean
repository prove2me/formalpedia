-- Prove2me | Theorems.hex_59.hex_c1.Thm_GlobalTheory_kerIdeal_finrank_eq_pow_of_idempotent
-- name    : GlobalTheory.kerIdeal_finrank_eq_pow_of_idempotent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:27:07.214722+00:00
-- url     : https://prove2.me/theorems/59c1a7d6-ae0c-5a0c-8f6c-fdace869cef0
-- title:
--   Global Theory: ker Ideal finrank eq pow of idempotent
-- statement:
--   The Global Theory construction uses the ker Ideal finrank eq pow of idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerIdealFinrankEqPowOfIdempotent.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerIdealFinrankEqPowOfIdempotent.lean#L49-L57

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_c9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealMulOfIdempotentsStatement
import Definitions.hex_03.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealSuccLeMulLevelsStatement
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerIdealFinrankEqPowOfIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.kerIdeal_finrank_eq_pow_of_idempotent : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (G : PDivGroup p k) (u v : G ⟶ G), u + v = 𝟙 G → u ≫ v = 0 → v ≫ u = 0 →
    ∃ h₀ : ℕ, ∀ n : ℕ, Module.finrank k (G.A n ⧸ kerIdeal (u.app n)) = p ^ (n * h₀) := by sorry
