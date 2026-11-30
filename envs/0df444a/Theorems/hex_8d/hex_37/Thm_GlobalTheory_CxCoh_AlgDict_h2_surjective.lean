-- Prove2me | Theorems.hex_8d.hex_37.Thm_GlobalTheory_CxCoh_AlgDict_h2_surjective
-- name    : GlobalTheory.CxCoh.AlgDict.h2_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:04.021126+00:00
-- url     : https://prove2.me/theorems/8d37a207-739b-4c8c-bda0-dd0ff644f6c1
-- title:
--   Alg Dict: h2 surjective
-- statement:
--   The Alg Dict construction uses the h2 surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L91-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L91-L110

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.AlgDict
universe u
variable {R : Type} [CommRing R] {C : Type u} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {C' : Type u} [Category.{0} C'] (G : C' ⥤ C)

theorem GlobalTheory.CxCoh.AlgDict.h2_surjective (hs : Function.Surjective (CoefMap.restrict F G).pull2) :
    Function.Surjective ((Cx.single (Coef.ofAlg F)).resMap G).h2 := by sorry
