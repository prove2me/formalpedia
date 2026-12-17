-- Prove2me | Theorems.hex_c4.hex_c2.Thm_GlobalTheory_Mum_ChartDescent_exists_descent
-- name    : GlobalTheory.Mum.ChartDescent.exists_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:19:17.993721+00:00
-- url     : https://prove2.me/theorems/c4c2cb15-c5cd-5e6c-bb7f-d183299e8913
-- title:
--   Chart Descent: exists descent
-- statement:
--   The Chart Descent construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentOfChartsPulledBackFromFlat.lean#L49-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentOfChartsPulledBackFromFlat.lean#L49-L92

import Mathlib
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
import Definitions.hex_a2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOverlapEqPreimageOpenOfFibreStableStatement
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlapsStatement
import Definitions.hex_b6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOverlapDiagonalAndTransferStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentTransitionDiagonalInclusionOverBaseStatement
import Definitions.hex_16.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedChartTransitionsCocycleStatement
import Definitions.hex_96.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueCopiesOfSchemeCocycleStatement
import Definitions.hex_f0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueGlueMapsOpenCoverSameSourceStatement
import Definitions.hex_65.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfIsPullbackOnOpenCoverTargetStatement
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentInvariantOfChartwiseProjectionStatement
import Definitions.hex_bc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfChartsPulledBackFromFlat
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_CompIdem_exists_descent
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_DegKer_exists_descent
import Theorems.hex_00.hex_31.Thm_GlobalTheory_DescTheta_exists_descent
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_HomDerivDescent_exists_descent
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_LevelExpansion_exists_descent
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_2d.hex_5b.Thm_GlobalTheory_PointDescent_exists_descent
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_SpecialTorsion_exists_descent
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_UU_PackageDescent_exists_descent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ChartDescent

theorem GlobalTheory.Mum.ChartDescent.exists_descent : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (S X : Scheme.{0}) (π : S ⟶ Sp R) (f : X ⟶ S), IsProper π → Surjective π → IsIntegral S → ∀ (Φ : pullback f (pullback.fst π π) ⟶ pullback f (pullback.snd π π)), Φ ≫ pullback.snd _ _ = pullback.snd _ _ → ∀ (U : Over (Sp R)), Flat U.hom → ∀ (J : Type) (e : J → (pullback U.hom π ⟶ X)), (∀ j, IsOpenImmersion (e j)) → (∀ j, e j ≫ f = pullback.snd _ _) → (∀ x : X, ∃ j, x ∈ Set.range (e j)) → (∀ (j : J) (T : Scheme.{0}) (y₁ y₂ : T ⟶ pullback U.hom π) (s : T ⟶ pullback π π), y₁ ≫ pullback.fst _ _ = y₂ ≫ pullback.fst _ _ → y₁ ≫ pullback.snd _ _ = s ≫ pullback.fst π π → y₂ ≫ pullback.snd _ _ = s ≫ pullback.snd π π → ∀ z : T ⟶ pullback f (pullback.fst π π), z ≫ pullback.fst _ _ = y₁ ≫ e j → z ≫ pullback.snd _ _ = s → z ≫ Φ ≫ pullback.fst _ _ = y₂ ≫ e j) → ∃ (G : Over (Sp R)) (β : X ⟶ G.left) (ψ : J → (U.left ⟶ G.left)), (∀ j, IsOpenImmersion (ψ j) ∧ ψ j ≫ G.hom = U.hom ∧ e j ≫ β = pullback.fst _ _ ≫ ψ j) ∧ (∀ g : G.left, ∃ j, g ∈ Set.range (ψ j)) ∧ IsPullback β f G.hom π ∧ pullback.fst f (pullback.fst π π) ≫ β = Φ ≫ pullback.fst f (pullback.snd π π) ≫ β := by sorry
