-- Prove2me | Theorems.hex_c3.hex_76.Thm_GlobalTheory_T_algebra_coefficients_restriction_bijective
-- name    : GlobalTheory.T.algebra_coefficients_restriction_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:26.027046+00:00
-- url     : https://prove2.me/theorems/c3768540-b949-5b3d-af11-360d0d36f5f3
-- title:
--   T: algebra coefficients restriction bijective
-- statement:
--   The T construction uses the algebra coefficients restriction bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algebra_coefficients_restriction_bijective : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C), Function.Bijective (CoefMap.restrict F G).pull1 → Function.Bijective (CoefMap.restrict F G).pull2 → ((Cx.single (Coef.ofAlg F)).resMap G).PullbackBijectiveDegreesOneTwo := by sorry
