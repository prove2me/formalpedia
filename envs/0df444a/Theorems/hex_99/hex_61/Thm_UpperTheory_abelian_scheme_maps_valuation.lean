-- Prove2me | Theorems.hex_99.hex_61.Thm_UpperTheory_abelian_scheme_maps_valuation
-- name    : UpperTheory.abelian_scheme_maps_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:23:16.237813+00:00
-- url     : https://prove2.me/theorems/9961173c-6c69-5899-bed9-f2449ca590d4
-- title:
--   Upper Theory: abelian scheme maps valuation
-- statement:
--   The Upper Theory construction uses the abelian scheme maps valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AbelianSchemeMapsValuation.lean#L133-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AbelianSchemeMapsValuation.lean#L133-L167

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_b5.hex_5e.Def_Development_AutomorphicArithmetic_DivisorFrames_AbelianSchemeMapsValuation
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo
noncomputable section
open UpperTheory.FrameMove GlobalTheory.Published.SemiAbelianHomExtension

theorem UpperTheory.abelian_scheme_maps_valuation :
    GlobalTheory.Published.SemiAbelianHomExtension → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l₁ l₂ : Level H} {c₁ : Coeff l₁} {c₂ : Coeff l₂} {X₀ X₁ X₂ : Scheme.{0}} {t₀ : SAB H X₀} {t₁ : SAB H X₁} {t₂ : SAB H X₂} {g₁ : X₀ ⟶ X₁} {g₂ : X₀ ⟶ X₂} (μ₁ : SABMap t₀ t₁ g₁) (μ₂ : SABMap t₀ t₂ g₂) (K : Type) [Field K] (R : ValuationSubring K), IsDiscreteValuationRing R → ∀ (y : Sp K ⟶ X₀) (a₁ : Sp R ⟶ X₁) (a₂ : Sp R ⟶ X₂), y ≫ g₁ = spMap R.subtype ≫ a₁ → y ≫ g₂ = spMap R.subtype ≫ a₂ → ∀ (φ₁ : c₁.F →+* R) (φ₂ : c₂.F →+* R), (∀ τ a, φ₁ (embK c₁ τ a) = φ₂ (embK c₂ τ a)) → ∀ f₂ : Vecs Dw t₂ R, LocM.IsFrame t₂ φ₂ a₂ f₂ → ∃ (f₁ : Vecs Dw t₁ R) (v : Vecs Dw t₀ K), LocM.IsFrame t₁ φ₁ a₁ f₁ ∧ ∀ τ i, IsTanAtG t₀ y (v τ i) ∧ v τ i ≫ μ₁.φ = f₁.bc R.subtype τ i ∧ v τ i ≫ μ₂.φ = f₂.bc R.subtype τ i := by sorry
