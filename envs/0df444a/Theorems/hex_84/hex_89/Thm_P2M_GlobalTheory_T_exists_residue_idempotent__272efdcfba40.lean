-- Prove2me | Theorems.hex_84.hex_89.Thm_P2M_GlobalTheory_T_exists_residue_idempotent__272efdcfba40
-- name    : P2M_GlobalTheory_T_exists_residue_idempotent__272efdcfba40
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:32:59.992744+00:00
-- url     : https://prove2.me/theorems/8489b6eb-7fe9-5083-bbbd-765e3e787f2c
-- title:
--   P2 M Global Theory T exists residue idempotent  272efdcfba40: P2 M Global Theory T exists residue idempotent  272efdcfba40
-- statement:
--   The P2 M Global Theory T exists residue idempotent  272efdcfba40 construction uses the P2 M Global Theory T exists residue idempotent  272efdcfba40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotent
import Mathlib
import Definitions.hex_76.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_residue_idempotent__272efdcfba40 : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Finite (IsLocalRing.ResidueField A)] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ] [Nontrivial Λ], ∃ x : Λ, x * x - x ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A Λ) ∧ (∀ y : Λ, ∃ c : A, x * y * x - c • x ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A Λ)) ∧ ∃ (N : ℕ) (a b : Fin N → Λ), ∑ i, a i * x * b i - 1 ∈ (IsLocalRing.maximalIdeal A) • (⊤ : Submodule A Λ) := by sorry

alias «GlobalTheory».«T».«exists_residue_idempotent'» := P2M_GlobalTheory_T_exists_residue_idempotent__272efdcfba40
