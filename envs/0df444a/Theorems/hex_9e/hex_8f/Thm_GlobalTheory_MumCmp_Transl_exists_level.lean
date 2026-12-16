-- Prove2me | Theorems.hex_9e.hex_8f.Thm_GlobalTheory_MumCmp_Transl_exists_level
-- name    : GlobalTheory.MumCmp.Transl.exists_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:58:03.96788+00:00
-- url     : https://prove2.me/theorems/9e8fbf1c-70c4-56fb-96dc-15ed1c96c17b
-- title:
--   Transl: exists level
-- statement:
--   The Transl construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoUniformisationTranslateOrderTwo.lean#L360-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoUniformisationTranslateOrderTwo.lean#L360-L454

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisedAbelianSchemesIso
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedTranslatedBundleIsoPsiZeroStatement
import Definitions.hex_24.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisationTranslateOrderTwo
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_71.hex_d6.Thm_GlobalTheory_Ex_FibIso_exists_level
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_ExpCmp_exists_level
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_LN_PreUnique_exists_level
import Theorems.hex_dd.hex_f5.Thm_GlobalTheory_LevelPullIso_exists_level
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_cb.hex_8d.Thm_GlobalTheory_ThetaSysOfObj_exists_level
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_TripleTheta_exists_level
import Theorems.hex_16.hex_36.Thm_GlobalTheory_UT_PullDescent_exists_level
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_UU_TwistNonvan_exists_level
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.Transl
open TorusInvariance WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] {e : ℕ}
variable {a : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ G} {ae : 𝟙_ _ ⟶ thickObj R I e G}
  (hae : ae.left ≫ (fstG I e G).left = thick R I e ≫ a.left)
include hae
variable {D D' : DegData R I} {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {U : UnifPre I D A G}
  {U' : UnifPre I D' A' G}
  (u : LB.Iso (D'.toPre.P.L.pull (U'.gt e).pG.left) (D.toPre.P.L.pull ((tr ae).left ≫ (U.gt e).pG.left)))
variable {wL : LB.Iso U'.LG.L (U.LG.L.pull (tr a).left)} (hw : PGen wL)
  (sq : ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G).left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι)
    (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (U.gt e).pG.left ((tr ae).left (r z)) ∈ D.toPre.P.L.U jM →
    (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (tr a).left ((fstG I e G).left (r z)) ∈ U.LG.L.U jL →
    (fstG I e G).left (r z) ∈ U'.LG.L.U jL' →
    gw u r z jM (fun _ => jM') * gw (U'.w e) r z jM' (fun _ => jL') =
      gw (U.w e) (r ≫ (tr ae).left) z jM (fun _ => jL) * gw wL (r ≫ (fstG I e G).left) z jL jL')
include sq
include hw
omit u sq
set_option maxHeartbeats 400000

theorem GlobalTheory.MumCmp.Transl.exists_level [IsLocalRing R] (hG : IsSemiAbelian G) (ha : a ^ 2 = 1)
    (hf : Function.Surjective G.hom.appTop.hom)
    (hs : Function.Surjective ((snd G (G ⊗ G)).left ≫ (snd G G).left ≫ G.hom).appTop.hom)
    (β : D'.toPre.P.A ⟶ D.toPre.P.A) (hβ : (U'.gt e).pG.left ≫ β.left = (U.gt e).pG.left)
    (be : (thickObj R I e D'.toPre.P.A).left ⟶ D.toPre.P.A.left)
    (hb : (tr ae).left ≫ (U.gt e).pG.left = (U'.gt e).q.left ≫ be) :
    ∃ v : LB.Iso (D'.toPre.P.L.pull (fstG I e D'.toPre.P.A).left) (D.toPre.P.L.pull be), v.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G).left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι)
      (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (U.gt e).pG.left ((tr ae).left (r z)) ∈ D.toPre.P.L.U jM →
      (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (tr a).left ((fstG I e G).left (r z)) ∈ U.LG.L.U jL →
      (fstG I e G).left (r z) ∈ U'.LG.L.U jL' →
      gw v (r ≫ (U'.gt e).q.left) z jM (fun _ => jM') * gw (U'.w e) r z jM' (fun _ => jL') =
        gw (U.w e) (r ≫ (tr ae).left) z jM (fun _ => jL) * gw wL (r ≫ (fstG I e G).left) z jL jL' := by sorry
