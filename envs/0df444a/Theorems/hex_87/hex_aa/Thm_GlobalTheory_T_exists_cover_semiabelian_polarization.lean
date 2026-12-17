-- Prove2me | Theorems.hex_87.hex_aa.Thm_GlobalTheory_T_exists_cover_semiabelian_polarization
-- name    : GlobalTheory.T.exists_cover_semiabelian_polarization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:07:38.244063+00:00
-- url     : https://prove2.me/theorems/87aa82a0-d181-5495-a226-13c6cbe29105
-- title:
--   T: exists cover semiabelian polarization
-- statement:
--   The T construction uses the exists cover semiabelian polarization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverSemiabelianPolarization.lean#L468-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverSemiabelianPolarization.lean#L468-L476

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_81.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusExtendsSemiabelian
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_6a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOne
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_1d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTorusExtensionOfSurjectivePointsStatement
import Definitions.hex_76.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteExtensionCurveCover
import Definitions.hex_9d.hex_e1.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitTorusBaseChangeSemiabelian
import Definitions.hex_25.hex_82.Def_Development_AutomorphicArithmetic_DivisorFrames_RosatiPolarisedDescendsFiniteField
import Definitions.hex_e0.hex_fa.Def_Development_AutomorphicArithmetic_DivisorFrames_RosatiActionPullback
import Definitions.hex_1a.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_WtGeneric
import Definitions.hex_8e.hex_24.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitTorusPullbackGenericFibre
import Definitions.hex_74.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_TorusWeightUnitLocal
import Definitions.hex_fa.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_WeightUnitsSectionAtPoint
import Definitions.hex_0c.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_SmoothPointQuasiFiniteNeighbourhood
import Definitions.hex_e4.hex_76.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteCoverOfQuasiFinite
import Definitions.hex_45.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_QuasiFiniteRationalAfterExtension
import Definitions.hex_51.hex_7a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlatRationalSectionExtends
import Definitions.hex_77.hex_7e.Def_Development_AutomorphicArithmetic_DivisorFrames_GoodOpenTranslateSection
import Definitions.hex_de.hex_41.Def_Development_AutomorphicArithmetic_DivisorFrames_GoodOpenPullback
import Definitions.hex_88.hex_d7.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitTorusClosedImmersion
import Definitions.hex_ee.hex_f7.Def_Development_AutomorphicArithmetic_DivisorFrames_SemiabelianQuotientTorusInvariants
import Definitions.hex_3d.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_LieQuotientKernelTorus
import Definitions.hex_90.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_AbelianQuotientInheritsAction
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverSemiabelianPolarization
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.T.exists_cover_semiabelian_polarization : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
  (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C],
  IsSmoothProjCurve k C → ∀ (G : Over C) [GrpObj G] [IsSemiAbelian G] (i : OAct (𝓞 E) G), PolGen (H.bar : 𝓞 E →+* 𝓞 E) i →
  ∃ (C₁ : Scheme.{0}) (_ : Algebra k Γ(C₁, ⊤)) (_ : IsIntegral C₁) (π : C₁ ⟶ C), IsSmoothProjCurve k C₁ ∧ IsCover k π ∧
    ∃ (G₁ : Over C₁) (_ : GrpObj G₁) (_ : IsSemiAbelian G₁) (i₁ : OAct (𝓞 E) G₁) (φ : G₁.left ⟶ G.left), IsActPull i₁ i π φ ∧
    ∃ (G' : Over C₁) (_ : GrpObj G') (_ : IsSemiAbelian G') (i' : OAct (𝓞 E) G') (ρ : G₁ ⟶ G') (_ : IsMonHom ρ),
      (∀ a, i₁.act a ≫ ρ = ρ ≫ i'.act a) ∧ Epi (lieMap ρ) ∧
      (∃ r : ℕ, Nonempty (kernel (lieMap ρ) ≅ GlobalTheory.QCoh.freeModule C₁ (Fin r))) ∧ AbGen (H.bar : 𝓞 E →+* 𝓞 E) i' := by sorry
