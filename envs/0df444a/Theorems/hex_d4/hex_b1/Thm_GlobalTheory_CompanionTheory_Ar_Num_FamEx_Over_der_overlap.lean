-- Prove2me | Theorems.hex_d4.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_der_overlap
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.der_overlap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:22:46.245602+00:00
-- url     : https://prove2.me/theorems/d4b111a3-9dc3-5aa5-b701-18b4cf111028
-- title:
--   Over: der overlap
-- statement:
--   The Over construction uses the der overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L159-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L159-L276

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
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
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.der_overlap {R₁ R₂ R' : Type} [CommRing R₁] [IsDomain R₁] [CommRing R₂] [IsDomain R₂] [IsIntegrallyClosed R₂]
    [IsNoetherianRing R₂] [CommRing R'] [IsDomain R'] [IsIntegrallyClosed R'] [IsNoetherianRing R']
    [Algebra R₁ R'] [Algebra R₂ R'] {T : Type} [CommGroup T] [Finite T] (Γ₁ : QFGroup R₁ T) (Γ₂ : QFGroup R₂ T)
    (Γ' : QFGroup R' T) {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom)
    {x₁ : Spec (CommRingCat.of R₁) ⟶ S} {x₂ : Spec (CommRingCat.of R₂) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
    (hx₁ : Spec.map (CommRingCat.ofHom (algebraMap R₁ R')) ≫ x₁ = x')
    (hx₂ : Spec.map (CommRingCat.ofHom (algebraMap R₂ R')) ≫ x₂ = x') {N : ℕ} (hN : (N : R') ≠ 0)
    {i₁ : Γ₁.G.left ⟶ G.left} {i₂ : Γ₂.G.left ⟶ G.left} {F₁ : Γ'.G.left ⟶ Γ₁.G.left} {F₂ : Γ'.G.left ⟶ Γ₂.G.left}
    (hF₁ : Γ'.IsBaseChange Γ₁ (algebraMap R₁ R') F₁) (hF₂ : Γ'.IsBaseChange Γ₂ (algebraMap R₂ R') F₂)
    (hi₂ : Γ₂.IsTorsionAlong G x₂ N i₂) (hi' : Γ'.IsTorsionAlong G x' N (F₁ ≫ i₁)) (hFi : F₂ ≫ i₂ = F₁ ≫ i₁)
    (fl₁ : Module.Flat R₁ R') (fl₂ : Module.Flat R₂ R') (h : R₂) [IsLocalization.Away h R']
    (inj₂ : Function.Injective (algebraMap R₂ R'))
    {L₁ L₂ L' : Type} [AddCommGroup L₁] [Module R₁ L₁] [AddCommGroup L₂] [Module R₂ L₂] [AddCommGroup L'] [Module R' L']
    (M₁ : LieModel G x₁ L₁) (M₂ : LieModel G x₂ L₂) (M' : LieModel G x' L') (β₁ : L₁ → L')
    (β₂ : L₂ →ₛₗ[algebraMap R₂ R'] L')
    (hβ₁ : ∀ e, (M'.pt (β₁ e)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R₁ R'))) ≫ (M₁.pt e).left)
    (hβ₂ : ∀ e, (M'.pt (β₂ e)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R₂ R'))) ≫ (M₂.pt e).left)
    (hspan : Submodule.span R' (Set.range β₁) = ⊤) (hfin : Module.Finite R₂ L₂)
    {f₁ : T → R₁} (hf₁ : f₁ ∈ Γ₁.btOrder ⊤) (h1 : f₁ 1 = 0) {u₁ : Module.Dual R₁ L₁}
    (hu : Γ₁.IsDerAtOne i₁ M₁ N f₁ u₁) (v' : Module.Dual R' L') (hv' : ∀ e, v' (β₁ e) = algebraMap R₁ R' (u₁ e)) :
    ∃ (m : ℕ) (f₂ : T → R₂) (u₂ : Module.Dual R₂ L₂),
      (∀ t, algebraMap R₂ R' (f₂ t) = algebraMap R₂ R' h ^ m * algebraMap R₁ R' (f₁ t)) ∧
      Γ₂.IsDerAtOne i₂ M₂ N f₂ u₂ ∧ ∀ e, algebraMap R₂ R' (u₂ e) = algebraMap R₂ R' h ^ m * v' (β₂ e) := by sorry
