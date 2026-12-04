-- Prove2me | Theorems.hex_86.hex_c3.Thm_P2M_GlobalTheory_PsiRing_basis_prod_fam_T_zero_bdde1ec1650b
-- name    : P2M_GlobalTheory_PsiRing_basis_prod_fam_T_zero_bdde1ec1650b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:37.742138+00:00
-- url     : https://prove2.me/theorems/86c37041-ec1d-58e6-be35-f41739fc6b2f
-- title:
--   P2 M Global Theory Psi Ring basis prod fam T zero bdde1ec1650b: P2 M Global Theory Psi Ring basis prod fam T zero bdde1ec1650b
-- statement:
--   The P2 M Global Theory Psi Ring basis prod fam T zero bdde1ec1650b construction uses the P2 M Global Theory Psi Ring basis prod fam T zero bdde1ec1650b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaSectionNonzeroFibresLocalRing.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaSectionNonzeroFibresLocalRing.lean#L22-L27

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_b1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsLocalModelOfIntegral
import Definitions.hex_68.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPsiThetaExpansionPsiRelation
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroFibresLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
open GlobalTheory.PsiRing
noncomputable section
open GlobalTheory GlobalTheory.PsiRing

theorem P2M_GlobalTheory_PsiRing_basis_prod_fam_T_zero_bdde1ec1650b {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (T : Over (Spec (CommRingCat.of R)))
    (U : Type) [CommGroup U] (h : ((T ⊗ D.P.A).left ⟶ D.P.A.left) → U) :
    ∏ k, h (famφT D T 0 k) ^ DegPre.famε 1 k = h (snd T D.P.A).left := by sorry

alias «GlobalTheory».«PsiRing».«basis_prod_famφT_zero» := P2M_GlobalTheory_PsiRing_basis_prod_fam_T_zero_bdde1ec1650b
