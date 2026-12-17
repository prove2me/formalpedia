-- Prove2me | Theorems.hex_78.hex_87.Thm_GlobalTheory_KSBaseChange_rel_pair
-- name    : GlobalTheory.KSBaseChange.rel_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:07:21.802073+00:00
-- url     : https://prove2.me/theorems/788728e0-9928-5532-a914-abfee2cf42ee
-- title:
--   KSBase Change: rel pair
-- statement:
--   The KSBase Change construction uses the rel pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechKodairaSpencerPullbackSemiAbelianMap.lean#L106-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechKodairaSpencerPullbackSemiAbelianMap.lean#L106-L252

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTranslateLiftsSemiAbelianTripleMapStatement
import Definitions.hex_55.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldPullbackBaseChangeDerivationStatement
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerOfCohomologousCocycleStatement
import Definitions.hex_c4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreProductAffineOpenClosureLegsEqTopStatement
import Definitions.hex_8b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecAppLETopEq
import Definitions.hex_f1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfIsTranslate
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionEqBasePoint
import Definitions.hex_c5.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeformationChartPointSpecMap
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffine
import Definitions.hex_14.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDerivationsEqZeroKillingBothFactorsStatement
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsoOntoPullbackIntertwinesTransitionsStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerPullbackSemiAbelianMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.KSBaseChange.rel_pair {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'} {g : X' ⟶ X} (mu : SABMap t' t g)
    (U : X.affineOpens) (U' : X'.affineOpens) (hU : U'.1 ≤ g ⁻¹ᵁ U.1) {n : ℕ}
    {v : Fin n → (Sp (DualNumber Γ(X, U.1)) ⟶ t.G.left)} {v' : Fin n → (Sp (DualNumber Γ(X', U'.1)) ⟶ t'.G.left)}
    (hv : ∀ i, IsTanAtG t (chart U) (v i)) (hv' : ∀ i, IsTanAtG t' (chart U') (v' i))
    (hvv : ∀ i, v' i ≫ mu.φ = spMap (dualMap (g.appLE U.1 U'.1 hU).hom) ≫ v i) (Θ : Matrix (Fin n) (Fin n) Γ(X, U.1))
    {j₁ j₂ : t.PP.L.ι} {W₁ W₂ : t.G.left.Opens} (hW₁ : W₁ ≤ t.G.hom ⁻¹ᵁ U.1)
    (d₁ d₂ : ∀ O : t.G.left.Opens, Γ(t.G.left, O) → Γ(t.G.left, O))
    (hrel : ∀ (O : t.G.left.Opens), O ≤ W₁ ⊓ W₂ → ∀ (f : Γ(t.G.left, O)) (S : Type) [CommRing S]
      (φ : Γ(X, U.1) →+* S) (g₀ : Sp S ⟶ t.G.left) (w : Fin n → (Sp (DualNumber S) ⟶ t.G.left)),
      g₀ ≫ t.G.hom = spMap φ ≫ chart U → ⊤ ≤ g₀ ⁻¹ᵁ O → (∀ a, IsTranslate t φ g₀ (v a) (w a)) →
      valR g₀ O (d₁ O f - d₂ O f) =
        ∑ a, ∑ b, φ (Θ a b) * ((valR (w b) _ (t.PP.L.g j₁ j₂).val).snd * valR g₀ _ (t.PP.L.g j₁ j₂)⁻¹.val) *
          (valR (w a) O f).snd)
    (D' : Γ(X', U'.1) → Γ(X', U'.1)) (e₁ e₂ : ∀ O : t'.G.left.Opens, Γ(t'.G.left, O) → Γ(t'.G.left, O))
    (he₁ : IsField (mu.φ ⁻¹ᵁ W₁ ⊓ t'.G.hom ⁻¹ᵁ U'.1) e₁) (he₂ : IsField (mu.φ ⁻¹ᵁ W₂ ⊓ t'.G.hom ⁻¹ᵁ U'.1) e₂)
    (hl₁ : ∀ (O' : t'.G.left.Opens) (h' : O' ≤ t'.G.hom ⁻¹ᵁ U'.1), O' ≤ mu.φ ⁻¹ᵁ W₁ → ∀ r,
      e₁ O' ((t'.G.hom.appLE U'.1 O' h').hom r) = (t'.G.hom.appLE U'.1 O' h').hom (D' r))
    (hl₂ : ∀ (O' : t'.G.left.Opens) (h' : O' ≤ t'.G.hom ⁻¹ᵁ U'.1), O' ≤ mu.φ ⁻¹ᵁ W₂ → ∀ r,
      e₂ O' ((t'.G.hom.appLE U'.1 O' h').hom r) = (t'.G.hom.appLE U'.1 O' h').hom (D' r))
    (hc₁ : ∀ (O : t.G.left.Opens) (O' : t'.G.left.Opens) (h : O' ≤ mu.φ ⁻¹ᵁ O), O ≤ W₁ → O' ≤ t'.G.hom ⁻¹ᵁ U'.1 →
      ∀ f, e₁ O' ((mu.φ.appLE O O' h).hom f) = (mu.φ.appLE O O' h).hom (d₁ O f))
    (hc₂ : ∀ (O : t.G.left.Opens) (O' : t'.G.left.Opens) (h : O' ≤ mu.φ ⁻¹ᵁ O), O ≤ W₂ → O' ≤ t'.G.hom ⁻¹ᵁ U'.1 →
      ∀ f, e₂ O' ((mu.φ.appLE O O' h).hom f) = (mu.φ.appLE O O' h).hom (d₂ O f))
    (Ω : t'.G.left.Opens) (hΩ : Ω ≤ mu.φ ⁻¹ᵁ (t.PP.L.U j₁ ⊓ t.PP.L.U j₂))
    (O : t'.G.left.Opens) (hO : O ≤ mu.φ ⁻¹ᵁ (W₁ ⊓ W₂) ⊓ t'.G.hom ⁻¹ᵁ U'.1) (hOΩ : O ≤ Ω) (f : Γ(t'.G.left, O))
    (S : Type) [CommRing S] (φS : Γ(X', U'.1) →+* S) (g₀ : Sp S ⟶ t'.G.left)
    (w : Fin n → (Sp (DualNumber S) ⟶ t'.G.left))
    (hg₀ : g₀ ≫ t'.G.hom = spMap φS ≫ chart U') (hO₀ : ⊤ ≤ g₀ ⁻¹ᵁ O)
    (hw : ∀ b, IsTranslate t' φS g₀ (v' b) (w b)) :
    valR g₀ O (e₁ O f - e₂ O f) =
      ∑ b, ∑ b', φS (((g.appLE U.1 U'.1 hU).hom.mapMatrix Θ) b b') *
        ((valR (w b') Ω (res hΩ (pullU mu.φ _ (t.PP.L.g j₁ j₂))).val).snd *
          valR g₀ Ω (res hΩ (pullU mu.φ _ (t.PP.L.g j₁ j₂)))⁻¹.val) * (valR (w b) O f).snd := by sorry
