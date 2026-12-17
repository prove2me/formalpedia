-- Prove2me | Theorems.hex_a1.hex_d2.Thm_GlobalTheory_DualCon_Assemble_exists_point
-- name    : GlobalTheory.DualCon.Assemble.exists_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:39:15.942208+00:00
-- url     : https://prove2.me/theorems/a1d260d0-23a7-5a12-94e4-538713bea2ca
-- title:
--   Assemble: exists point
-- statement:
--   The Assemble construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentingSchemeOfFiniteSurjectiveLift.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentingSchemeOfFiniteSurjectiveLift.lean#L61-L74

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ab.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenChartOfSmoothFamilyGeomFibreInjectiveStatement
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOpenChartsAdditiveFamiliesRepresentingStatement
import Definitions.hex_f3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsAdditiveLineBundleFamiliesUniqueIso
import Definitions.hex_5b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSmoothGeomConnectedDescendFiniteSurjectiveStatement
import Definitions.hex_66.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsLiftPt
import Definitions.hex_cf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentingSchemeOfFiniteSurjectiveLift
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_ArcPoint_exists_point
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_BoxSection_exists_point
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_DualCon_Fam_ev
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_FormalPoint_exists_point
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_GradedBezoutCount_exists_point
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_05.hex_28.Thm_GlobalTheory_LocTriv_exists_point
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_SS_TorusSlice_exists_point
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_ShapePull_exists_point
import Theorems.hex_c2.hex_e9.Thm_GlobalTheory_SharpAdjoint_exists_point
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_TorsionZero_exists_point
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_TorusGrading_exists_point
import Theorems.hex_c9.hex_53.Thm_GlobalTheory_UU_UnitCob_exists_point
import Theorems.hex_1d.hex_b5.Thm_GlobalTheory_UU_UnitRigid_exists_point
import Theorems.hex_b9.hex_b6.Thm_GlobalTheory_ZH_ConeClosed_exists_point
import Theorems.hex_32.hex_70.Thm_GlobalTheory_ZH_ConePrime_exists_point
import Theorems.hex_83.hex_0c.Thm_GlobalTheory_ZH_LocThetaConv_exists_point
import Theorems.hex_42.hex_75.Thm_GlobalTheory_ZH_SecProp_exists_point
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_ZM_PELRep_exists_point
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_ZM_SFam_exists_point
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.Assemble
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]

theorem GlobalTheory.DualCon.Assemble.exists_point {B S' U : Over S} {P : LB (A ⊗ B).left} (hP : P.IsLB) {M : LB (A ⊗ U).left} (hM : M.IsLB)
    {j : U ⊗ S' ⟶ B} [IsOpenImmersion j.left] (h : Same A M P (fst U S') j) {K : Type} [Field K]
    {s : Sp K ⟶ S} {N : LB (A ⊗ Over.mk s).left} (hN : N.IsLB) (x : Over.mk s ⟶ B)
    (hx : LBIso N (ev P (fst A _) (snd A _ ≫ x))) (hr : x.left (default : PrimeSpectrum K) ∈ Set.range j.left) :
    ∃ u : Over.mk s ⟶ U, Same A N M (𝟙 _) u := by sorry
