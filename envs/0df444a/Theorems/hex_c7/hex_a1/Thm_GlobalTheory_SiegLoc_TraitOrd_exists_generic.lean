-- Prove2me | Theorems.hex_c7.hex_a1.Thm_GlobalTheory_SiegLoc_TraitOrd_exists_generic
-- name    : GlobalTheory.SiegLoc.TraitOrd.exists_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:36.363083+00:00
-- url     : https://prove2.me/theorems/c7a1c5ff-b228-5133-979f-48c8285ace39
-- title:
--   Trait Ord: exists generic
-- statement:
--   The Trait Ord construction uses the exists generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyProperExtension.lean#L66-L81

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionClosedPoint
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_d3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialFormOnChartRing
import Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
import Definitions.hex_2f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftFiniteCoverStatement
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelPullbackDvrExtensionStatement
import Definitions.hex_2e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegenerationDataNormalRingStatement
import Definitions.hex_5e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidifiedSymmetricLineBundleGroupPullbackStatement
import Definitions.hex_3e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalPolarizationOfMumfordBundleSiegelFibreStatement
import Definitions.hex_92.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformisationBaseChangeWithCoordinatesStatement
import Definitions.hex_7d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationLineBundleUnifIsoStatement
import Definitions.hex_dd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnifPolarizationSquareIsoStatement
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_GenericHom_exists_generic
import Theorems.hex_44.hex_da.Thm_GlobalTheory_GrpDense_exists_generic
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_Reg_CellChart_exists_generic
import Theorems.hex_a9.hex_54.Thm_GlobalTheory_SS_HtForm_exists_generic
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_fc.hex_5d.Thm_GlobalTheory_ZH_ClosLift_exists_generic
import Theorems.hex_05.hex_b9.Thm_GlobalTheory_ZH_ConePrime_exists_generic
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_ZH_PowSec_exists_generic
import Theorems.hex_df.hex_8c.Thm_GlobalTheory_ZH_ZHPre_exists_generic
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
import Theorems.hex_b1.hex_d3.Thm_ReciprocityTheory_PGsh_Up_DeterminantValuationBounds_exists_generic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegLoc GlobalTheory.SiegLoc.TraitOrd
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {F : SFam g n ζ} {S : Scheme.{0}} {j : F.X ⟶ S} [IsOpenImmersion j]
  {G : Over S} [GrpObj G] {e : F.univ.A.left ⟶ G.left}

theorem GlobalTheory.SiegLoc.TraitOrd.exists_generic (he : IsGrpPullback F.univ.A G j e) {V : Type} [CommRing V] [IsDomain V]
    (G'' : Over (Sp V)) [GrpObj G''] (π'' : G''.left ⟶ G.left) (ξ'' : Sp V ⟶ S)
    (h'' : IsGrpPullback G'' G ξ'' π'') (hr : Set.range (jK V ≫ ξ'') ⊆ Set.range j) :
    ∃ (y : Sp (FractionRing V) ⟶ F.X) (α : ((Over.pullback (jK V)).obj G'').left ⟶ F.univ.A.left)
      (α₂ : (G2 ((Over.pullback (jK V)).obj G'')).left ⟶ (G2 F.univ.A).left), y ≫ j = jK V ≫ ξ'' ∧
      IsGrpPullback ((Over.pullback (jK V)).obj G'') F.univ.A y α ∧ α ≫ e = pullback.fst G''.hom (jK V) ≫ π'' ∧
      IsSquare α α₂ := by sorry
