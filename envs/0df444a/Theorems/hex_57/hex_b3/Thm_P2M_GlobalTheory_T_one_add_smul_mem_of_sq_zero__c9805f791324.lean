-- Prove2me | Theorems.hex_57.hex_b3.Thm_P2M_GlobalTheory_T_one_add_smul_mem_of_sq_zero__c9805f791324
-- name    : P2M_GlobalTheory_T_one_add_smul_mem_of_sq_zero__c9805f791324
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:29.65296+00:00
-- url     : https://prove2.me/theorems/57b38865-c5bd-4fcd-ab91-37dba71ab9ea
-- title:
--   P2 M Global Theory T one add smul mem of sq zero  c9805f791324: P2 M Global Theory T one add smul mem of sq zero  c9805f791324
-- statement:
--   The P2 M Global Theory T one add smul mem of sq zero  c9805f791324 construction uses the P2 M Global Theory T one add smul mem of sq zero  c9805f791324 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OneAddSmulMemOfSqZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OneAddSmulMemOfSqZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneAddSmulMemOfSqZero
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneAddSmulMemOfSqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_one_add_smul_mem_of_sq_zero__c9805f791324 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsQGroup Γ → ∀ ε : Matrix ι ι ℂ, ε * ε = 0 → 1 + ε ∈ Γ → ∀ t : ℂ, 1 + t • ε ∈ Γ := by sorry

alias «GlobalTheory».«T».«one_add_smul_mem_of_sq_zero'» := P2M_GlobalTheory_T_one_add_smul_mem_of_sq_zero__c9805f791324
