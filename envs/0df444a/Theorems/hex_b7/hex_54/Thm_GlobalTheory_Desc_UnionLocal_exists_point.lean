-- Prove2me | Theorems.hex_b7.hex_54.Thm_GlobalTheory_Desc_UnionLocal_exists_point
-- name    : GlobalTheory.Desc.UnionLocal.exists_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:15:22.468373+00:00
-- url     : https://prove2.me/theorems/b754ed9f-31a6-52f0-ac11-f65354fd0e33
-- title:
--   Union Local: exists point
-- statement:
--   The Union Local construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGroupRangeUnionClosedFibres.lean#L71-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGroupRangeUnionClosedFibres.lean#L71-L103

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_07.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSmoothGroupOverNbhdStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemRange
import Definitions.hex_23.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpLawAndUnitAgreeOfOpenInDescentModelStatement
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianIdentityComponent
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGroupRangeUnionClosedFibres
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_ArcPoint_exists_point
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_BoxSection_exists_point
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_FormalPoint_exists_point
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_GradedBezoutCount_exists_point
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.UnionLocal

theorem GlobalTheory.Desc.UnionLocal.exists_point {P S₀ S : Scheme.{0}} (p : P ⟶ S₀) (s : S ⟶ S₀) (H₁ H₂ : Over S) [GrpObj H₁] [GrpObj H₂]
    (h₁ : H₁.left ⟶ P) (h₂ : H₂.left ⟶ P) (o₁ : OpenIn h₁ H₁.hom p s) (o₂ : OpenIn h₂ H₂.hom p s)
    (hs : Smooth H₁.hom) (hc : GeometricallyConnected H₁.hom) (hm : MulAgree H₁ H₂ h₁ h₂) (ho : OneAgree s s H₁ H₂ h₁ h₂)
    (y : H₁.left) : ∃ y' : H₂.left, h₂ y' = h₁ y ∧ H₂.hom y' = H₁.hom y := by sorry
