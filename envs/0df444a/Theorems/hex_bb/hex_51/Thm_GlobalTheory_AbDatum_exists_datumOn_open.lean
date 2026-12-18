-- Prove2me | Theorems.hex_bb.hex_51.Thm_GlobalTheory_AbDatum_exists_datumOn_open
-- name    : GlobalTheory.AbDatum.exists_datumOn_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:43.245487+00:00
-- url     : https://prove2.me/theorems/bb5165a8-5731-5016-9f12-bf111f9c03b1
-- title:
--   Ab Datum: exists datum On open
-- statement:
--   The Ab Datum construction uses the exists datum On open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericExtendsOverOpen.lean#L439-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericExtendsOverOpen.lean#L439-L488

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_07.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfFibres
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianShortExact
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_fe.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplectic
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOfBijectiveLiftSemi
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_52.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasicoherentHomFromAffine
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeAffineBaseChange
import Definitions.hex_0a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
import Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueRight
import Definitions.hex_22.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueLeftStatement
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackFstComm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceLinear
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackDeRhamMapExists
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationDeRhamFirst
import Definitions.hex_f4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationDeRhamSecond
import Definitions.hex_88.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationHodgeSubSecond
import Definitions.hex_fd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfEpiVectorBundleSameRank
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
import Definitions.hex_92.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEq
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_fa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplOfIff
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusOpenFamilyOverLevel
import Definitions.hex_af.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeRhamRingActionStatement
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariantStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationPairingEquivariantStatement
import Definitions.hex_bb.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEquivariantDeRhamStatement
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBaseStatement
import Definitions.hex_c1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianAbelianNearGenericPointStatement
import Definitions.hex_0b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.CechPic
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.PrincipalPolPairing
open GlobalTheory.QCoh (appLinear)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDatum
variable {O : Type} [CommRing O] {T : Scheme.{0}} {A : Over T} [GrpObj A] {g : ℕ} {H : T.Modules}
  {e : ∀ (V : T.Opens) (hV : IsAffineOpen V), Γ(H, V) ≃ₗ[Γ(T, V)] primDR (onAff A hV)}

theorem GlobalTheory.AbDatum.exists_datumOn_open (hD : DualAbelianScheme) (hC : ConjugateFiltration) (hP : CovTop.Hypotheses2) (c : O →+* O)
    (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [CharP k q] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
    (hc : IsSmoothProjCurve k C) {G : Over C} [GrpObj G] [hG : IsSemiAbelian G] (i : OAct O G)
    (Q : Out.PolAV (Sp C.functionField)) (j₀ : OAct O Q.A) (φ₀ : Q.A.left ⟶ G.left)
    (h₀ : CurveRootGeometry.IsActPull j₀ i (CurveRootGeometry.genPt C) φ₀) (hr : CurveRootGeometry.IsRosati c Q j₀) {U : C.Opens} (hU : genericPoint C ∈ U)
    {A : Over U.toScheme} [GrpObj A] (hA : IsAbelianScheme A) {j : OAct O A} {φ : A.left ⟶ G.left}
    (h : CurveRootGeometry.IsActPull j i U.ι φ) :
    ∃ (P : LB (A ⊗ A).left) (g : ℕ) (hg : IsVB (omega G) g) (d : TwoSeq.DieuDatumOn q k c i g U.ι),
      IsSelfDual c j P ∧ IsDRDatumOn q k c i j h.1 P hg d ∧
      ∀ (ψ : Q.A.left ⟶ A.left) (m : (Q.A ⊗ Q.A).left ⟶ (A ⊗ A).left), ψ ≫ φ = φ₀ →
        m ≫ (fst A A).left = (fst Q.A Q.A).left ≫ ψ → m ≫ (snd A A).left = (snd Q.A Q.A).left ≫ ψ →
        LBIso (P.pull m) (abelian₂ Q.A Q.L) := by sorry
