-- Prove2me | Theorems.hex_c0.hex_60.Thm_GlobalTheory_ChainPts_SysB_HT_exists_comb
-- name    : GlobalTheory.ChainPts.SysB.HT.exists_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:30:42.312681+00:00
-- url     : https://prove2.me/theorems/c060a302-1166-505a-9fa1-695143d3d1b5
-- title:
--   HT: exists comb
-- statement:
--   The HT construction uses the exists comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L166-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L166-L210

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsion
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_FlagEmb_exists_comb
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_e9.hex_57.Thm_GlobalTheory_GermJets_exists_comb
import Theorems.hex_56.hex_80.Thm_GlobalTheory_GrCl_RowCombination_exists_comb
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_8d.hex_3d.Thm_GlobalTheory_IntAdeleComplete_exists_comb
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_7a.hex_e7.Thm_GlobalTheory_LineNorm_WedgeMax_exists_comb
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_LocM_IsFrame_exists_comb
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_RigidGeneric_exists_comb
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_SaturatedSections_exists_comb
import Theorems.hex_84.hex_33.Thm_GlobalTheory_SecLimit_exists_comb
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_06.hex_82.Thm_GlobalTheory_TermSize_exists_comb
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_ThetaToObj_exists_comb
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_UU_ExpTotal_exists_comb
import Theorems.hex_19.hex_be.Thm_GlobalTheory_UU_SchurComp_exists_comb
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_df.hex_e9.Thm_GlobalTheory_ZH_AbPol_exists_comb
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_ZH_AdaptedSpan_exists_comb
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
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
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.HT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {p : ℕ} [hp : Fact p.Prime] {X : Scheme.{0}}
  {tX : SAB H X} {A : Type} [CommRing A] {x : Sp A ⟶ X} {t : SAB H (Sp A)} {φ : t.G.left ⟶ tX.G.left}
  {GG : PDivGroup p A}
variable {O : Type} [CommRing O] [Algebra A O] (φ) (θ : TorsionMap t.G GG)
variable {φ}

theorem GlobalTheory.ChainPts.SysB.HT.exists_comb [IsDomain A] {Dw : Datum H} {act : PDivGroup.Action (𝓞 E) GG} {pol : GG ≅ GG.dual}
    {θ : TorsionMap t.G GG} {ε : (PDivGroup.mu p A).Tate} {τ : Dw.La →+ GG.Tate} (hP : IsPropG Dw t GG act pol θ ε τ)
    (b : Module.Basis (Fin GG.height) ℤ Dw.La) (K : Type) [Field K] [Algebra A K] (h0 : (p : K) ≠ 0)
    (hK : Set.range (spMap (algebraMap A K)) ⊆ abLocus t.G) (f : (SpAlg A K ⟶ t.G) →* Kˣ) :
    ∃ k : Fin GG.height → Fin p, ∀ z : Tors t.G (p ^ 1) K,
      (f z.1 : K) = θ.pt 1 K z (charElem (∑ j, (k j : ℕ) • (hP.constTate b).t' j) 1) := by sorry
