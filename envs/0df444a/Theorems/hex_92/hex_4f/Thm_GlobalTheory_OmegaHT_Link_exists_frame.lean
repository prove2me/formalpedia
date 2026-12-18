-- Prove2me | Theorems.hex_92.hex_4f.Thm_GlobalTheory_OmegaHT_Link_exists_frame
-- name    : GlobalTheory.OmegaHT.Link.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:36:22.02098+00:00
-- url     : https://prove2.me/theorems/924f7795-04ef-51ba-ad75-e5e4c2758d3b
-- title:
--   Link: exists frame
-- statement:
--   The Link construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaLinkStatement.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaLinkStatement.lean#L61-L104

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Definitions.hex_51.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFrameTransitionCoefficients
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFrameCoefficients
import Definitions.hex_5b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundleStatement
import Definitions.hex_19.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPointStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatement
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_AdLat_Complete_exists_frame
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_CoordSep_exists_frame
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Ex_ThetaSeries_exists_frame
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_10.hex_8e.Thm_GlobalTheory_InducingAut_exists_frame
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_PeriodOnto_exists_frame
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_PowUnif_exists_frame
import Theorems.hex_55.hex_cf.Thm_GlobalTheory_Reg_VecComb_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_UT_CoefPhi_exists_frame
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_UT_MixedConv_exists_frame
import Theorems.hex_59.hex_2d.Thm_GlobalTheory_UT_ProdConv_exists_frame
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_fa.hex_94.Thm_GlobalTheory_ZH_IotaShift_exists_frame
import Theorems.hex_fc.hex_52.Thm_GlobalTheory_ZH_RatModel_Lat_exists_frame
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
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
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Link
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull GlobalTheory.TanSec
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {X : Scheme.{0}} (t : SAB H X)

theorem GlobalTheory.OmegaHT.Link.exists_frame {Z S : Scheme.{0}} (π : Z ⟶ X) (h : S ⟶ Z) {V : S.Opens} (hV : IsAffineOpen V) {g : ℕ}
    {e : Fin g → (Sp (DualNumber Γ(S, V)) ⟶ t.G.left)} (he : IsTanBasis t (R := Γ(S, V)) (hV.fromSpec ≫ h ≫ π) e) :
    ∃ ε : Fin g → Γ((Scheme.Modules.pullback h).obj (dual ((Scheme.Modules.pullback π).obj (omega t.G))), V),
      VB.IsFrame ε ∧ ∀ (k : Type) [Field k] (κ : Γ(S, V) →+* k) (l : Fin g)
        (hv : IsTanAtG t (spMap κ ≫ hV.fromSpec ≫ h ≫ π) (spMap (Formalism.L2.Pj.dualMap κ) ≫ e l)) {U : X.Opens}
        (hU : ⊤ ≤ (spMap κ ≫ hV.fromSpec ≫ h ≫ π) ⁻¹ᵁ U) (s : Γ(omega t.G, U)) {T : Z.Opens} (hT : T ≤ π ⁻¹ᵁ U)
        {T' : S.Opens} (hT' : T' ≤ V) (hTT : T' ≤ h ⁻¹ᵁ T) (hw : ⊤ ≤ (spMap κ ≫ hV.fromSpec) ⁻¹ᵁ T'),
        (Scheme.ΓSpecIso (.of k)).hom ((spMap κ ≫ hV.fromSpec).appLE T' ⊤ hw
          (dualApp ((theta h _).app V (ε l)) hT' (pullbackSections h _ hTT (pullbackSections π _ hT s)))) =
          tanEv t hv hU s := by sorry
