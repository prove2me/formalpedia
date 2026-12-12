-- Prove2me | Theorems.hex_ce.hex_f2.Thm_GlobalTheory_ExtUnique_exists_hom_of_rel
-- name    : GlobalTheory.ExtUnique.exists_hom_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:20:52.689586+00:00
-- url     : https://prove2.me/theorems/cef2a032-0d64-57a3-b60e-91d98525dbb6
-- title:
--   Ext Unique: exists hom of rel
-- statement:
--   The Ext Unique construction uses the exists hom of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianIsoOfExtensionIso.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianIsoOfExtensionIso.lean#L20-L50

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_54.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIsoOfExtensionIso
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_85.hex_43.Thm_GlobalTheory_KS_EpsBundle_uniq
import Theorems.hex_10.hex_e6.Thm_GlobalTheory_KernelYoneda_exists_hom_of_rel
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] SplitExt.free SplitExt.finite
open GlobalTheory GlobalTheory.ExtUnique
variable {S : Scheme.{0}} {G G' B : Over S}

theorem GlobalTheory.ExtUnique.exists_hom_of_rel (q : G ⟶ B) (q' : G' ⟶ B) [Flat q'.left] [Surjective q'.left] [QuasiCompact q'.left]
    (R : ∀ {Z : Over S}, (Z ⟶ G) → (Z ⟶ G') → Prop)
    (nat : ∀ {Z Z' : Over S} (h : Z' ⟶ Z) {g : Z ⟶ G} {g' : Z ⟶ G'}, R g g' → R (h ≫ g) (h ≫ g'))
    (base : ∀ {Z : Over S} {g : Z ⟶ G} {g' : Z ⟶ G'}, R g g' → g ≫ q = g' ≫ q')
    (uniq : ∀ {Z : Over S} {g : Z ⟶ G} {g₁ g₂ : Z ⟶ G'}, R g g₁ → R g g₂ → g₁ = g₂)
    (loc : ∀ {Z : Over S} (g : Z ⟶ G) (g' : Z ⟶ G'), g ≫ q = g' ≫ q' → ∃ g'', R g g'') :
    ∃ φ : G ⟶ G', R (𝟙 G) φ := by sorry
