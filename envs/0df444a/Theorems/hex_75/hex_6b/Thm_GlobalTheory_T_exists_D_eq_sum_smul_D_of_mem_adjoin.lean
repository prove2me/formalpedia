-- Prove2me | Theorems.hex_75.hex_6b.Thm_GlobalTheory_T_exists_D_eq_sum_smul_D_of_mem_adjoin
-- name    : GlobalTheory.T.exists_D_eq_sum_smul_D_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:56:52.498521+00:00
-- url     : https://prove2.me/theorems/756b19ad-27e2-5e2a-a418-4ac081ed1dae
-- title:
--   T: exists D eq sum smul D of mem adjoin
-- statement:
--   The T construction uses the exists D eq sum smul D of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DadjCombinationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DadjCombinationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_59.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DadjCombination
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_04.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DadjCombinationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_D_eq_sum_smul_D_of_mem_adjoin : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (n : ℕ) (u : Fin n → F), ∀ v ∈ Algebra.adjoin k (Set.range u), ∃ c : Fin n → F, (∀ j, c j ∈ Algebra.adjoin k (Set.range u)) ∧ D k K (algebraMap F K v) = ∑ j, algebraMap F K (c j) • D k K (algebraMap F K (u j)) := by sorry
