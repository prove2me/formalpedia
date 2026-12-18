-- Prove2me | Theorems.hex_ae.hex_95.Thm_P2M_GlobalTheory_Cube_PullHom_cechClass___28d892c4a4e9
-- name    : P2M_GlobalTheory_Cube_PullHom_cechClass___28d892c4a4e9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:07:42.500728+00:00
-- url     : https://prove2.me/theorems/ae952c94-84df-5894-94fa-c5b6ebc04e56
-- title:
--   P2 M Global Theory Cube Pull Hom cech Class   28d892c4a4e9: P2 M Global Theory Cube Pull Hom cech Class   28d892c4a4e9
-- statement:
--   The P2 M Global Theory Cube Pull Hom cech Class   28d892c4a4e9 construction uses the P2 M Global Theory Cube Pull Hom cech Class   28d892c4a4e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SchemeCechComparisonNaturalRefinement.lean#L55-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SchemeCechComparisonNaturalRefinement.lean#L55-L73

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FlatHermRootLineDegree
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_6d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAbPullApp
import Definitions.hex_39.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModuleCubePullHomTermCommCechDifferentialStatement
import Definitions.hex_fa.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechComparisonDegreeZeroAlternatingPullbackStatement
import Definitions.hex_4c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SchemeCechComparisonNaturalRefinement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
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
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open GlobalTheory.PD
noncomputable section
open GlobalTheory
open SheafPull
open GlobalTheory.Cube GlobalTheory.Cube.PullHom
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R S : Type} [Ring R] [Ring S]
  {σ : R →+* S} {τ : κ → ι}

theorem P2M_GlobalTheory_Cube_PullHom_cechClass___28d892c4a4e9 {S₀ : ShortComplex (Cube.{0} ι R)} {S₁ : ShortComplex (Cube.{0} κ S)}
    (hS₀ : (S₀.map (cechFunctor ι R)).ShortExact) (hS₁ : (S₁.map (cechFunctor κ S)).ShortExact)
    (ψ₁ : Cube.PullHom σ τ S₀.X₁ S₁.X₁) (ψ₂ : Cube.PullHom σ τ S₀.X₂ S₁.X₂)
    (ψ₃ : Cube.PullHom σ τ S₀.X₃ S₁.X₃)
    (hf : ∀ s x, ψ₂.app s ((S₀.f.app (s.image τ)).hom x) = (S₁.f.app s).hom (ψ₁.app s x))
    (hg : ∀ s x, ψ₃.app s ((S₀.g.app (s.image τ)).hom x) = (S₁.g.app s).hom (ψ₂.app s x))
    (p : ℕ) (x₃ : LinearMap.ker (Cube.d S₀.X₃ (p + 1)))
    (y₃ : LinearMap.ker (Cube.d S₁.X₃ (p + 1))) (hy : y₃.1 = ψ₃.term (p + 1) x₃.1) :
    ∃ (x₁ : LinearMap.ker (Cube.d S₀.X₁ (p + 1 + 1)))
      (y₁ : LinearMap.ker (Cube.d S₁.X₁ (p + 1 + 1))),
      y₁.1 = ψ₁.term (p + 1 + 1) x₁.1 ∧
      (hS₀.δ p (p + 1) rfl).hom (cechClass S₀.X₃ p x₃) = cechClass S₀.X₁ (p + 1) x₁ ∧
      (hS₁.δ p (p + 1) rfl).hom (cechClass S₁.X₃ p y₃) = cechClass S₁.X₁ (p + 1) y₁ := by sorry

alias «GlobalTheory».«Cube».«PullHom».«cechClass_δ» := P2M_GlobalTheory_Cube_PullHom_cechClass___28d892c4a4e9
