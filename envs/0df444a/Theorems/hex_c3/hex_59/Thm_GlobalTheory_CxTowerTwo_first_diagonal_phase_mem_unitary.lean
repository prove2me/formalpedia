-- Prove2me | Theorems.hex_c3.hex_59.Thm_GlobalTheory_CxTowerTwo_first_diagonal_phase_mem_unitary
-- name    : GlobalTheory.CxTowerTwo.first_diagonal_phase_mem_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:03.718992+00:00
-- url     : https://prove2.me/theorems/c359e056-97d4-56ff-bfca-ac850d160f38
-- title:
--   Cx Tower Two: first diagonal phase mem unitary
-- statement:
--   The Cx Tower Two construction uses the first diagonal phase mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L26-L31

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]

theorem GlobalTheory.CxTowerTwo.first_diagonal_phase_mem_unitary (K : Cx C₁) (c : K.T1) : K.D1 c ∈ K.Z2 := by sorry
