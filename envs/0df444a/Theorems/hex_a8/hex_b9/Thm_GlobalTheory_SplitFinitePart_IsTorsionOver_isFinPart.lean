-- Prove2me | Theorems.hex_a8.hex_b9.Thm_GlobalTheory_SplitFinitePart_IsTorsionOver_isFinPart
-- name    : GlobalTheory.SplitFinitePart.IsTorsionOver.isFinPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:56:17.113372+00:00
-- url     : https://prove2.me/theorems/a8b9f2cd-ed60-5cbb-9582-06d881be097d
-- title:
--   Is Torsion Over: is Fin Part
-- statement:
--   The Is Torsion Over construction uses the is Fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalFiniteTorsionSplitting.lean#L179-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalFiniteTorsionSplitting.lean#L179-L251

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFiniteStatement
import Definitions.hex_09.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIntegralHom
import Definitions.hex_d3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAV
import Definitions.hex_c0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFiniteTorsionSplitting
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SplitFinitePart
variable {X S Z : Scheme.{0}} {G : Over X} [GrpObj G] {x : S ⟶ X} {q : ℕ} {π : Z ⟶ S} {κ : Over.mk (π ≫ x) ⟶ G}

theorem GlobalTheory.SplitFinitePart.IsTorsionOver.isFinPart {E : Type} [Field E] [NumberField E] [IsCMField E]
    {Ho : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (t : SAB Ho X) {κ : Over.mk (π ≫ x) ⟶ t.G} (h : IsTorsionOver t.G x q π κ)
    [AlgebraicGeometry.IsReduced Z] {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [Module.Free A B] (a : Sp A ⟶ S) [Mono a] (j : Sp B ⟶ Z) [IsOpenImmersion j]
    (hj : j ≫ π = spMap (algebraMap A B) ≫ a) (H : Z.Opens) (hr : Set.range j = (H : Set Z) ∩ π ⁻¹' Set.range a)
    (W W₁ W₂ : S.Opens) (hW : ∀ y, a y ∈ W) (hW₁ : ∀ y, a y ∈ W₁) (hW₂ : ∀ y, a y ∈ W₂)
    (hsec : ∀ z ∈ H, ∃ s : W.toScheme ⟶ Z, s ≫ π = W.ι ∧ (∀ w, s w ∈ H) ∧ z ∈ Set.range s)
    (hone : ∀ (T : Over X) (z : T.left ⟶ Z), z ≫ κ.left = (1 : T ⟶ t.G).left → ∀ s, π (z s) ∈ W₁ → z s ∈ H)
    (hmul : ∀ (T : Over X) (w w' : T ⟶ t.G)
      (z z' z'' : T.left ⟶ Z), z ≫ κ.left = w.left → z' ≫ κ.left = w'.left → z'' ≫ κ.left = (w * w').left →
      z' ≫ π = z ≫ π → z'' ≫ π = z ≫ π → (∀ s, z s ∈ H) → (∀ s, z' s ∈ H) → ∀ s, π (z s) ∈ W₂ → z'' s ∈ H)
    (u : Over.mk (spMap (algebraMap A B) ≫ a ≫ x) ⟶ t.G) (hu : u.left = j ≫ κ.left) :
    IsFinPart t (a ≫ x) q u := by sorry
