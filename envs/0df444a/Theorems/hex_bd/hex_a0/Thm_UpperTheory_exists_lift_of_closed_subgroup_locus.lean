-- Prove2me | Theorems.hex_bd.hex_a0.Thm_UpperTheory_exists_lift_of_closed_subgroup_locus
-- name    : UpperTheory.exists_lift_of_closed_subgroup_locus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:59:08.899474+00:00
-- url     : https://prove2.me/theorems/bda0adb4-5258-55bd-9444-f72e87a0c89f
-- title:
--   Upper Theory: exists lift of closed subgroup locus
-- statement:
--   The Upper Theory construction uses the exists lift of closed subgroup locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftOfClosedSubgroupLocus.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsLiftOfClosedSubgroupLocus.lean#L166-L184

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_07.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SubRepPull
import Definitions.hex_69.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactorStatement
import Definitions.hex_85.hex_f7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLiftOfClosedSubgroupLocus
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open UpperTheory.ProductProjectionSubgroup

theorem UpperTheory.exists_lift_of_closed_subgroup_locus :
    ∀ {S : Scheme.{0}} (Y A G : Over S) [GrpObj A] [GrpObj G] (inc : G ⟶ A) [IsFinite G.hom] [Etale G.hom] (U : (Y ⊗ G).left.Opens), Mono inc → IsMonHom inc → IsClosed (U : Set (Y ⊗ G).left) → (∀ (T' : Over S) (t : T' ⟶ Y), Set.range (lift t (1 : T' ⟶ G)).left ⊆ U ∧ ∀ a b : T' ⟶ G, Set.range (lift t a).left ⊆ U → Set.range (lift t b).left ⊆ U → Set.range (lift t (a * b⁻¹)).left ⊆ U) → ∀ (A₀ : Over Y.left) [GrpObj A₀] (φ₀ : A₀.left ⟶ A.left), IsGrpPullback A₀ A Y.hom φ₀ → ∃ (H : Over Y.left) (_ : GrpObj H) (j : H ⟶ A₀), IsMonHom j ∧ Mono j ∧ IsFinite H.hom ∧ Etale H.hom ∧ ∀ (T' : Over S) (t : T' ⟶ Y) (g : Over.mk t.left ⟶ A₀), (∃ h : Over.mk t.left ⟶ H, h ≫ j = g) ↔ ∃ a : T' ⟶ G, a.left ≫ inc.left = g.left ≫ φ₀ ∧ Set.range (lift t a).left ⊆ U := by sorry
