-- Prove2me | Theorems.hex_6c.hex_22.Thm_GlobalTheory_CxTowerTwo_h1_mk_eq_zero_iff_exists_d0
-- name    : GlobalTheory.CxTowerTwo.h1_mk_eq_zero_iff_exists_d0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:14.17263+00:00
-- url     : https://prove2.me/theorems/6c22a8ce-c6e4-52b1-b052-2cae246ef972
-- title:
--   Cx Tower Two: h1 mk eq zero iff exists d0
-- statement:
--   The Cx Tower Two construction uses the h1 mk eq zero iff exists d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L38-L39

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
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')

theorem GlobalTheory.CxTowerTwo.h1_mk_eq_zero_iff_exists_d0 {K : Cx C₁} (c : K.Z1) : (QuotientAddGroup.mk c : K.H1) = 0 ↔ ∃ w, K.D0 w = c := by sorry
