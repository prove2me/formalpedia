-- Prove2me | Theorems.hex_c5.hex_f4.Thm_P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_abelian_nat__5ff9c40c8439
-- name    : P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_abelian_nat__5ff9c40c8439
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:19.893717+00:00
-- url     : https://prove2.me/theorems/c5f46825-949e-5884-a188-5225a60c8477
-- title:
--   P2 M Global Theory T pow mem upper Ramification Group abelian nat  5ff9c40c8439: P2 M Global Theory T pow mem upper Ramification Group abelian nat  5ff9c40c8439
-- statement:
--   The P2 M Global Theory T pow mem upper Ramification Group abelian nat  5ff9c40c8439 construction uses the P2 M Global Theory T pow mem upper Ramification Group abelian nat  5ff9c40c8439 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperRamificationGroupAbelianNatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperRamificationGroupAbelianNatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupAbelianNat
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_98.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupAbelianNatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_abelian_nat__5ff9c40c8439 : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (M : IntermediateField F (SeparableClosure F)) [FiniteDimensional F ↥M] [IsAbelianGalois F ↥M] (p e n : ℕ), OrdIs F p e → ∀ σ ∈ upperRamificationGroup F ↥M (n : ℝ), σ ^ p ∈ upperRamificationGroup F ↥M ((min (2 * n) (n + e) : ℕ) : ℝ) := by sorry

alias «GlobalTheory».«T».«pow_mem_upperRamificationGroup_abelian_nat'» := P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_abelian_nat__5ff9c40c8439
