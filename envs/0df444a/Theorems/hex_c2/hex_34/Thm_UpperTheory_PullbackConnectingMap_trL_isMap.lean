-- Prove2me | Theorems.hex_c2.hex_34.Thm_UpperTheory_PullbackConnectingMap_trL_isMap
-- name    : UpperTheory.PullbackConnectingMap.trL_isMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:49:12.257823+00:00
-- url     : https://prove2.me/theorems/c2345f25-bb5f-5128-83b2-40c8e55b4189
-- title:
--   Pullback Connecting Map: tr L is Map
-- statement:
--   The Pullback Connecting Map construction uses the tr L is Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsComparisonFamilyNatural.lean#L809-L835
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsComparisonFamilyNatural.lean#L809-L835

import Mathlib
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermCompatId
import Definitions.hex_cd.hex_df.Def_Development_AutomorphicArithmetic_GenericGermInjectivity_CoverGeneric
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FunctionFieldOfFiniteEtaleCover
import Definitions.hex_e2.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_PullbackRestriction_AppRes
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_f7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominantStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RiemannFormHermitianLattice
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechHomologyEquivFamStatement
import Definitions.hex_4d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormRestrictAffineOpenStatement
import Definitions.hex_7f.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsComparisonFamilyNatural
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1 GlobalTheory.W1.Lef
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.PullbackConnectingMap
open UpperTheory.GenericCoverClass
variable {Z Y : Scheme.{0}} [IsIntegral Z] [IsIntegral Y] {p : Z ⟶ Sp ℂ} (p' : Y ⟶ Sp ℂ)
  [Smooth p] [Smooth p'] [inst : Algebra ℂ Z.functionField] [inst' : Algebra ℂ Y.functionField]
  {c : Y ⟶ Z} {ι : Type} {U : ι → Z.Opens} {B : Finset ι → Subalgebra ℂ Z.functionField}
  {B' : Finset ι → Subalgebra ℂ Y.functionField}
variable [Algebra Z.functionField Y.functionField] [IsScalarTower ℂ Z.functionField Y.functionField]
variable [LinearOrder ι] [IsFinite c] [Etale c]

theorem UpperTheory.PullbackConnectingMap.trL_isMap (hc : c ≫ p = p') (hinst : inst = ffAlg p) (hinst' : inst' = ffAlg p')
    (hU : IsAffCover p U B) (hU' : IsAffCover p' (fun i => c ⁻¹ᵁ U i) B')
    (hg : GermCompat c (algebraMap Z.functionField Y.functionField))
    (hfin : FiniteDimensional Z.functionField Y.functionField) (a : ℕ) :
    IsMap (omCx B' a) (omCx B a) (trL Z Y ι) := by sorry
