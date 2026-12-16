-- Prove2me | Theorems.hex_a0.hex_da.Thm_GlobalTheory_LocM_StepBasis_isComb_corr
-- name    : GlobalTheory.LocM.StepBasis.isComb_corr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:42:08.513339+00:00
-- url     : https://prove2.me/theorems/a0da42e8-d46a-56df-ada6-b511b7b85546
-- title:
--   Step Basis: is Comb corr
-- statement:
--   The Step Basis construction uses the is Comb corr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L74-L84

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Theorems.hex_48.hex_fc.Thm_GlobalTheory_LieMet_left_pushE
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
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv TanM)
open scoped MonObj
open GlobalTheory.LieMet (tanOf isTan_tv tan_ext pushE left_pushE isTan_map)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {X X₁ X₂ : Scheme.{0}} {t : SAB H X} {t₁ : SAB H X₁} {t₂ : SAB H X₂} {f₁ : X₁ ⟶ X} {f₂ : X₂ ⟶ X}
  (m₁ : SABMap t₁ t f₁) (m₂ : SABMap t₂ t f₂) {S : Type} [CommRing S] {x₁ : Sp S ⟶ X₁} {x₂ : Sp S ⟶ X₂}
  (hx : x₁ ≫ f₁ = x₂ ≫ f₂)
include hx

theorem GlobalTheory.LocM.StepBasis.isComb_corr {n : ℕ} {b₁ : Fin n → (Sp (DualNumber S) ⟶ t₁.G.left)} {b₂ : Fin n → (Sp (DualNumber S) ⟶ t₂.G.left)}
    (h₁ : ∀ j, IsTanAtG t₁ x₁ (b₁ j)) (h₂ : ∀ j, IsTanAtG t₂ x₂ (b₂ j)) (hb : ∀ j, b₁ j ≫ m₁.φ = b₂ j ≫ m₂.φ)
    {w₁ : Sp (DualNumber S) ⟶ t₁.G.left} {w₂ : Sp (DualNumber S) ⟶ t₂.G.left} (k₁ : IsTanAtG t₁ x₁ w₁)
    (k₂ : IsTanAtG t₂ x₂ w₂) (hw : w₁ ≫ m₁.φ = w₂ ≫ m₂.φ) {cf : Fin n → S} (hc : IsCombAtG t₁ x₁ b₁ cf w₁) :
    IsCombAtG t₂ x₂ b₂ cf w₂ := by sorry
