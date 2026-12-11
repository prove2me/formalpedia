-- Prove2me | Theorems.hex_83.hex_da.Thm_P2M_GlobalTheory_CechPoset___pull_b4fbede7b29b
-- name    : P2M_GlobalTheory_CechPoset___pull_b4fbede7b29b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:52:01.137551+00:00
-- url     : https://prove2.me/theorems/83da7b2d-524d-5b98-be54-525ddd18dc80
-- title:
--   P2 M Global Theory Cech Poset   pull b4fbede7b29b: P2 M Global Theory Cech Poset   pull b4fbede7b29b
-- statement:
--   The P2 M Global Theory Cech Poset   pull b4fbede7b29b construction uses the P2 M Global Theory Cech Poset   pull b4fbede7b29b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderedCechFiniteAffineCoverModelsStructureSheaf.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderedCechFiniteAffineCoverModelsStructureSheaf.lean#L45-L45

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_9e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPullOneBijectiveLatticeCoverStatement
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictFiniteAffineCoverInfClosedPull2BijectiveStatement
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Definitions.hex_d5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderedCechToCatCochainsZeroCoboundaryCommStatement
import Definitions.hex_20.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderedCechToCatCochainsOneCoboundaryCommStatement
import Definitions.hex_93.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingToOrderedCechDegreeTwoMemCocyclesTwoStatement
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderedCechDegreeZeroCocyclesCorrespondStatement
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechCocycleCohomologousPosetOneCocycleStatement
import Definitions.hex_b1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPrimitiveOfImageCoboundaryStatement
import Definitions.hex_63.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundaryStatement
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechCoboundaryOfDegreeTwoImageCoboundaryAlStatement
import Definitions.hex_10.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCompatibleFamilyToIntersectionsBijectiveStatement
import Definitions.hex_f7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTrivialBundleCechDifferentialCommStatement
import Definitions.hex_af.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTrivialBundleCechBijectiveOfAffineStatement
import Definitions.hex_92.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTrivialBundleCechOneTmulStatement
import Definitions.hex_df.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTrivialBundleCechPullbackCommStatement
import Definitions.hex_bc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechH1PullbackRefinementCompatStatement
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechH2PullbackRefinementCompatStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderedCechDifferentialZeroConstOneStatement
import Definitions.hex_d5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderedCechFiniteAffineCoverModelsStructureSheaf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechPoset

theorem P2M_GlobalTheory_CechPoset___pull_b4fbede7b29b : ∀ {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Algebra R R'] [Algebra R R''] {X X' X'' : Scheme.{0}} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {φ : X' ⟶ X} {φ' : X'' ⟶ X} (w' : φ ≫ s = s' ≫ spMap (algebraMap R R')) (w'' : φ' ≫ s = s'' ≫ spMap (algebraMap R R'')) (α : R' →ₐ[R] R'') (ψ : X'' ⟶ X') (wψ : ψ ≫ s' = s'' ≫ spMap (α : R' →+* R'')), ψ ≫ φ = φ' → ∀ {κ : Type} [LinearOrder κ] (D : κ → X.Opens) (hD' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, φ ⁻¹ᵁ D i)) (hD'' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, φ' ⁻¹ᵁ D i)) (hle : ∀ i, φ' ⁻¹ᵁ D i ≤ ψ ⁻¹ᵁ (φ ⁻¹ᵁ D i)) (p : ℕ) (z : R' ⊗[R] (GlobalTheory.AbLaw.cechLB s (LB.triv X) D).X p) (t : {s : Finset κ // s.card = p + 1}), Φ w'' D hD'' p (GlobalTheory.AbCoh.ext α _ z) t = (pullCoef wψ (fun i => φ ⁻¹ᵁ D i) hD' (fun i => φ' ⁻¹ᵁ D i) hD'' hle).α (ne t.1 (card_nonempty t)) (Φ w' D hD' p z t) := by sorry

alias «GlobalTheory».«CechPoset».«Φ_pull» := P2M_GlobalTheory_CechPoset___pull_b4fbede7b29b
