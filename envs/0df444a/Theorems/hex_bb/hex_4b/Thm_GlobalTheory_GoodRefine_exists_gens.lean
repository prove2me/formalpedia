-- Prove2me | Theorems.hex_bb.hex_4b.Thm_GlobalTheory_GoodRefine_exists_gens
-- name    : GlobalTheory.GoodRefine.exists_gens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:11.592383+00:00
-- url     : https://prove2.me/theorems/bb4b82e1-a68a-5f85-8c73-acafc93cf3db
-- title:
--   Good Refine: exists gens
-- statement:
--   The Good Refine construction uses the exists gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRefinedFlagChartIntegralPointsInOpen.lean#L34-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRefinedFlagChartIntegralPointsInOpen.lean#L34-L105

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AdjoinRatiosOfSpanEqTop
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRefinedFlagChartIntegralPointsInOpen
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.GoodRefine

theorem GlobalTheory.GoodRefine.exists_gens {O : Type} [CommRing O] {X : Scheme.{0}} (s : X ⟶ Sp O) [LocallyOfFiniteType s]
    {S : Set X} (hS : IsOpen S) {R V F : Type} [CommRing R] [CommRing V] [IsLocalRing V] [Field F]
    (w : Sp R ⟶ X) (b : O →+* R) (hb : w ≫ s = spMap b) (a : V →+* F) (ψ : R →+* F) (y' : Sp V ⟶ X)
    (hy : spMap ψ ≫ w = spMap a ≫ y') (hr : Set.range y' ⊆ S) :
    ∃ g : R, ψ g ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (i : R →+* R'), IsUnit (i g) → ∃ cs : Finset R',
      (∀ ψ' : R' →+* F, ψ'.comp i = ψ → ∀ x ∈ cs, ψ' x ∈ a.range) ∧
      ∀ (V₁ F₁ : Type) [CommRing V₁] [CommRing F₁] (a₁ : V₁ →+* F₁), Function.Injective a₁ →
        ∀ ψ₁ : R' →+* F₁, (∀ o, ψ₁ (i (b o)) ∈ a₁.range) → (∀ x ∈ cs, ψ₁ x ∈ a₁.range) →
        ∃ y₁ : Sp V₁ ⟶ X, spMap (ψ₁.comp i) ≫ w = spMap a₁ ≫ y₁ ∧ Set.range y₁ ⊆ S := by sorry
