-- Prove2me | Theorems.hex_7b.hex_a6.Thm_GlobalTheory_ChainPts_LatUniq_exists_hom
-- name    : GlobalTheory.ChainPts.LatUniq.exists_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:50:58.492217+00:00
-- url     : https://prove2.me/theorems/7ba6df3d-8022-5df3-bc89-bdf347f708f1
-- title:
--   Lat Uniq: exists hom
-- statement:
--   The Lat Uniq construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUniquenessOfCovering.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUniquenessOfCovering.lean#L47-L84

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.LatUniq
variable {X : Scheme.{0}} [IsIntegral X] {F G : X.Modules} {U : X.Opens} {r r' : ℕ}

theorem GlobalTheory.ChainPts.LatUniq.exists_hom (hG : GlobalTheory.VB.IsVB G r') (hU : (U : Set X).Nonempty) {s : Fin r → Γ(F, U)} {s' : Fin r → Γ(G, U)}
    (hs : GlobalTheory.VB.IsFrame s) (hs' : GlobalTheory.VB.IsFrame s')
    (H : ∀ x : X, ∃ (V : X.Opens) (e : Fin r → Γ(F, V)) (t : Fin r → Γ(G, V)), x ∈ V ∧ GlobalTheory.VB.IsFrame e ∧
      ∀ j, resM G inf_le_left (t j) = hs.equiv hs' (inf_le_right : V ⊓ U ≤ U) (resM F inf_le_left (e j))) :
    ∃ u : F ⟶ G, ∀ i, u.app U (s i) = s' i := by sorry
