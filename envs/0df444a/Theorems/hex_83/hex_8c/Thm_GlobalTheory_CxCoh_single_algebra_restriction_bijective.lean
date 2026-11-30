-- Prove2me | Theorems.hex_83.hex_8c.Thm_GlobalTheory_CxCoh_single_algebra_restriction_bijective
-- name    : GlobalTheory.CxCoh.single_algebra_restriction_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:17.475567+00:00
-- url     : https://prove2.me/theorems/838c81bc-2564-5226-870e-0e7ba81cdc5c
-- title:
--   Cx Coh: single algebra restriction bijective
-- statement:
--   The Cx Coh construction uses the single algebra restriction bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L114-L120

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

theorem GlobalTheory.CxCoh.single_algebra_restriction_bijective : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C]
    [Category.{0} C'] (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C),
    Function.Bijective (CoefMap.restrict F G).pull1 → Function.Bijective (CoefMap.restrict F G).pull2 →
    ((Cx.single (Coef.ofAlg F)).resMap G).PullbackBijectiveDegreesOneTwo := by sorry
