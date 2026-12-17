-- Prove2me | Theorems.hex_87.hex_9e.Thm_GlobalTheory_KSUniq_theta_eq_fibre
-- name    : GlobalTheory.KSUniq.theta_eq_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:14:52.880135+00:00
-- url     : https://prove2.me/theorems/879e172b-7ba4-5678-b633-0b22e897d630
-- title:
--   KSUniq: theta eq fibre
-- statement:
--   The KSUniq construction uses the theta eq fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidChartDualNumberDeformation.lean#L30-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidChartDualNumberDeformation.lean#L30-L176

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVInterior
import Definitions.hex_b0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechOneCoboundaryOfRefinementStatement
import Definitions.hex_a7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitExtendOfGeneric
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_16.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidChartDualNumberDeformation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSUniq
variable {K : Type} [Field K]

theorem GlobalTheory.KSUniq.theta_eq_fibre (P₀ : Out.PolAV (Sp K)) {n : ℕ} (u : Fin n → (epsR K ⟶ P₀.A)) (hu : IsLieBasis u)
    (dd : Fin n → ∀ O : P₀.A.left.Opens, Γ(P₀.A.left, O) → Γ(P₀.A.left, O)) (hdd : ∀ a, IsInvDer (u a) (dd a))
    {X Z : Scheme.{0}} (π : Z ⟶ X) (x0 : Sp K ⟶ X) (m : P₀.A.left ⟶ Z) (hm : IsPullback m P₀.A.hom π x0)
    {U : X.Opens} (hU : IsAffineOpen U) (L : LB Z) (hL : L.IsLB) (hiso : LBIso P₀.L (L.pull m))
    (D : Γ(X, U) → Γ(X, U)) (θ θ' : Matrix (Fin n) (Fin n) K)
    {J J' : Type} (W : J → Z.Opens) (W' : J' → Z.Opens) (j : J → L.ι) (j' : J' → L.ι)
    (d : J → ∀ O : Z.Opens, Γ(Z, O) → Γ(Z, O)) (d' : J' → ∀ O : Z.Opens, Γ(Z, O) → Γ(Z, O))
    (hWU : ∀ i, W i ≤ π ⁻¹ᵁ U) (hWU' : ∀ k, W' k ≤ π ⁻¹ᵁ U)
    (hWj : ∀ i, W i ≤ L.U (j i)) (hWj' : ∀ k, W' k ≤ L.U (j' k))
    (hcov : ∀ z : P₀.A.left, ∃ i, m z ∈ W i) (hcov' : ∀ z : P₀.A.left, ∃ k, m z ∈ W' k)
    (hf : ∀ i, GlobalTheory.LogKS.IsField (W i) (d i)) (hf' : ∀ k, GlobalTheory.LogKS.IsField (W' k) (d' k))
    (hl : ∀ i (h : W i ≤ π ⁻¹ᵁ U) (r : Γ(X, U)),
      d i (W i) ((π.appLE U (W i) h).hom r) = (π.appLE U (W i) h).hom (D r))
    (hl' : ∀ k (h : W' k ≤ π ⁻¹ᵁ U) (r : Γ(X, U)),
      d' k (W' k) ((π.appLE U (W' k) h).hom r) = (π.appLE U (W' k) h).hom (D r))
    (φ : Fin n → C1 (fun i => m ⁻¹ᵁ L.U i)) (hφ : IsDlog m L dd φ)
    (hP : ∀ i i' (O : Z.Opens), O ≤ W i ⊓ W i' → ∀ f, (m.app O).hom (d i O f - d i' O f) =
      ∑ a, (∑ b, constFn P₀.A.hom _ (θ a b) * rsT (φ b (j i) (j i')) (m ⁻¹ᵁ O)) * dd a _ ((m.app O).hom f))
    (hP' : ∀ k k' (O : Z.Opens), O ≤ W' k ⊓ W' k' → ∀ f, (m.app O).hom (d' k O f - d' k' O f) =
      ∑ a, (∑ b, constFn P₀.A.hom _ (θ' a b) * rsT (φ b (j' k) (j' k')) (m ⁻¹ᵁ O)) * dd a _ ((m.app O).hom f)) :
    θ = θ' := by sorry
