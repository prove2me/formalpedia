-- Prove2me | Theorems.hex_6d.hex_b8.Thm_P2M_GlobalTheory_T_exists_idempotent_sub_mem_of_pow_sub_mem__b4e3af9d32fc
-- name    : P2M_GlobalTheory_T_exists_idempotent_sub_mem_of_pow_sub_mem__b4e3af9d32fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:09.011243+00:00
-- url     : https://prove2.me/theorems/6db8ee10-16ea-54a2-848d-88082b98d56b
-- title:
--   P2 M Global Theory T exists idempotent sub mem of pow sub mem  b4e3af9d32fc: P2 M Global Theory T exists idempotent sub mem of pow sub mem  b4e3af9d32fc
-- statement:
--   The P2 M Global Theory T exists idempotent sub mem of pow sub mem  b4e3af9d32fc construction uses the P2 M Global Theory T exists idempotent sub mem of pow sub mem  b4e3af9d32fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIdempotentSubMemOfPowSubMemStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIdempotentSubMemOfPowSubMemStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSubMemOfPowSubMem
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_4d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSubMemOfPowSubMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_idempotent_sub_mem_of_pow_sub_mem__b4e3af9d32fc : ∀ (l : ℕ) [Fact l.Prime] {R : Type} [Ring R] [Algebra ℤ_[l] R] [Module.Finite ℤ_[l] R] (b : R), ∃ E : R, E * E = E ∧ ∀ (M : Submodule ℤ_[l] R) (c : R), (∀ n : ℕ, b ^ (n + 1) - c ∈ M) → E - c ∈ M := by sorry

alias «GlobalTheory».«T».«exists_idempotent_sub_mem_of_pow_sub_mem'» := P2M_GlobalTheory_T_exists_idempotent_sub_mem_of_pow_sub_mem__b4e3af9d32fc
