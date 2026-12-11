-- Prove2me | Theorems.hex_b7.hex_4b.Thm_GlobalTheory_CompanionTheory_SmallLift_transfer
-- name    : GlobalTheory.CompanionTheory.SmallLift.transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:22:28.174464+00:00
-- url     : https://prove2.me/theorems/b74b3bb9-682d-5583-b1cf-778f82267268
-- title:
--   Small Lift: transfer
-- statement:
--   The Small Lift construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPullbackSecondCohomologyOfEq.lean#L437-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsPullbackSecondCohomologyOfEq.lean#L437-L457

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_33.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Pull1RestrictPairRestriction
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_75.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackSecondCohomologyOfEq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_KeyBasis_transfer
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_Reg_ChartInt_transfer
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_SS_SpecialCount_transfer
import Theorems.hex_2c.hex_8e.Thm_GlobalTheory_SecLimit_IsBas_transfer
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_36.hex_db.Thm_GlobalTheory_SharpAdjoint_transfer
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallLift
open GlobalTheory.CompanionTheory.SysBC
variable {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {R R₀ K : Type} [CommRing R] [CommRing R₀] [CommRing K] [Algebra R R₀] [Algebra R K]
  {X₀ Y₀ Xk Yk : Scheme.{0}} {s : X ⟶ Sp R} {u : Y ⟶ Sp R} {s₀ : X₀ ⟶ Sp R₀} {u₀ : Y₀ ⟶ Sp R₀}
  {sk : Xk ⟶ Sp K} {uk : Yk ⟶ Sp K} {φ₀ : X₀ ⟶ X} {ψ₀ : Y₀ ⟶ Y} {φk : Xk ⟶ X} {ψk : Yk ⟶ Y}
  {f : Y ⟶ X} {f₀ : Y₀ ⟶ X₀} {fk : Yk ⟶ Xk}

theorem GlobalTheory.CompanionTheory.SmallLift.transfer {t : R} (w : f ≫ s = u ≫ spMap (RingHom.id R))
    (hX₀ : IsPullback φ₀ s₀ s (spMap (algebraMap R R₀))) (hY₀ : IsPullback ψ₀ u₀ u (spMap (algebraMap R R₀)))
    (e₀ : ψ₀ ≫ f = f₀ ≫ φ₀) (w₀ : f₀ ≫ s₀ = u₀ ≫ spMap (RingHom.id R₀))
    (hXk : IsPullback φk sk s (spMap (algebraMap R K))) (hYk : IsPullback ψk uk u (spMap (algebraMap R K)))
    (ek : ψk ≫ f = fk ≫ φk) (wk : fk ≫ sk = uk ≫ spMap (RingHom.id K))
    (ha : ExA (pullBC hY₀ (pairSys f)) t) (hb : ExB (pullBC hYk (pairSys f)) t)
    {c : HO1 s₀} {d : HO1 u₀} (hc : IsPullO w₀ c d)
    {z : H2 (OSys sk (pullSys hXk (idSys X)))} {y : H2 (OSys uk (pullSys hYk (idSys Y)))}
    (B₁ : Bd (pullBC hX₀ (idSys X)) (pullBC hXk (idSys X)) t ((resSys s₀ (pullSys hX₀ (idSys X))).pull1 c) z)
    (B₂ : Bd (pullBC hY₀ (idSys Y)) (pullBC hYk (idSys Y)) t ((resSys u₀ (pullSys hY₀ (idSys Y))).pull1 d) y) :
    (pcL hXk hYk ek wk).pull2 z = (rsL f hYk).pull2 y := by sorry
