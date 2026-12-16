-- Prove2me | Theorems.hex_b5.hex_0a.Thm_GlobalTheory_CompanionTheory_HopfLe_core_step
-- name    : GlobalTheory.CompanionTheory.HopfLe.core_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:05:24.348165+00:00
-- url     : https://prove2.me/theorems/b50a8d03-60f4-54e9-8982-7d0dd77e253c
-- title:
--   Hopf Le: core step
-- statement:
--   The Hopf Le construction uses the core step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1BoundaryOfBoundary.lean#L120-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1BoundaryOfBoundary.lean#L120-L220

import Mathlib
import Definitions.hex_23.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SlantProductSecondAction
import Definitions.hex_b1.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoboundaryCup1
import Definitions.hex_ae.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoboundaryCup0
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValSuccAbove
import Definitions.hex_9d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFactorOfExactIsField
import Definitions.hex_79.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDualFunctionalsOfLinearIndependent
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_47.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1BoundaryOfBoundary
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C]
variable (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.HopfLe.core_step [Fintype (Fin 1 ⥤ C)] [Fintype (Fin 2 ⥤ C)] (hR : IsField R)
    (hS : Function.Exact (Algebra.linearMap R (Cn F 0)) (dn F 0))
    (π : CoefMap (RingHom.id R) (box F) G) (m : CoefMap (RingHom.id R) F G) (hπ : AllQIso π)
    (T₀ : C) (ε : F.obj T₀ →ₐ[R] R) (g : ℕ) (x : Fin (g + 1) → Cn F 1) (hx : ∀ i, dn F 1 (x i) = 0)
    (hprim : ∀ i, ∃ u, pulln π 1 (pulln (boxL F) 1 (x i) + pulln (boxR F) 1 (x i)) - pulln m 1 (x i) = dn G 0 u)
    (Λ : Fin (g + 1) → Cn F 1 →ₗ[R] R) (hΛ : ∀ i, Λ i ∘ₗ dn F 0 = 0) (hΛ1 : ∀ i, Λ i (x i) = 1)
    (hΛ0 : ∀ i j, i ≠ j → Λ i (x j) = 0) (s : ℕ) (hs : s ≤ g) :
    ∃ (z : Cn F (s + 1)) (w : Cn (box F) (s + 1)), dn F (s + 1) z = 0 ∧ dn (box F) (s + 1) w = 0 ∧
      (∃ v, pulln π (s + 1) w - pulln m (s + 1) z = dn G s v) ∧ pulln (boxE F T₀ ε) (s + 1) w = z ∧
      (∀ i : Fin (g + 1), (i : ℕ) + s < g → IsB F (T F s (Λ i) w)) ∧
      ((∃ y, z = dn F s y) → ∃ y, x (Fin.last g) = dn F 0 y) := by sorry
