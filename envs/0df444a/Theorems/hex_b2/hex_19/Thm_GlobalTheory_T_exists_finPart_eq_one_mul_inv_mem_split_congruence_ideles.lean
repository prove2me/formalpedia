-- Prove2me | Theorems.hex_b2.hex_19.Thm_GlobalTheory_T_exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles
-- name    : GlobalTheory.T.exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:06:10.697219+00:00
-- url     : https://prove2.me/theorems/b2198d40-5495-54d2-b214-538b7f16df0d
-- title:
--   T: exists fin Part eq one mul inv mem split congruence ideles
-- statement:
--   The T construction uses the exists fin Part eq one mul inv mem split congruence ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdeles
import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (N : ℕ), 0 < N → ∀ x : (AF F ⊗[F] E)ˣ, ∃ z : (AF F ⊗[F] E)ˣ, finPartF F E (z : AF F ⊗[F] E) = 1 ∧ x * z⁻¹ ∈ GlobalTheory.HeckeSplitGen.grpHF σ N := by sorry
