-- Prove2me | Theorems.hex_c2.hex_92.Thm_GlobalTheory_CxTowerTwo_surj2
-- name    : GlobalTheory.CxTowerTwo.surj2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:40:56.855893+00:00
-- url     : https://prove2.me/theorems/c292a25a-fab7-558a-bf0f-21c76e79d286
-- title:
--   Cx Tower Two: surj2
-- statement:
--   The Cx Tower Two construction uses the surj2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L66-L74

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

theorem GlobalTheory.CxTowerTwo.surj2 (h : Function.Surjective m.h2) (y : K'.T2) (hy : y ∈ K'.Z2) :
    ∃ x ∈ K.Z2, ∃ w, y = m.p2 x + K'.D1 w := by sorry
