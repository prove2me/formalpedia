-- Prove2me | Theorems.hex_ac.hex_b9.Thm_GlobalTheory_CurveDer_fderiv_eq_sum
-- name    : GlobalTheory.CurveDer.fderiv_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:28:07.966379+00:00
-- url     : https://prove2.me/theorems/acb9286d-d140-590e-9a44-2497baf0b673
-- title:
--   Curve Der: fderiv eq sum
-- statement:
--   The Curve Der construction uses the fderiv eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTranslationSectionSum.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTranslationSectionSum.lean#L91-L114

import Mathlib
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTranslationSectionSum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts
open GlobalTheory.CxForm (relCot dRel)
open Filter Topology
open GlobalTheory GlobalTheory.CurveDer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S X : Scheme.{0}} {π : X ⟶ S} {e : S ⟶ X}
  {x : Sp ℂ ⟶ S} {c : E → (Sp ℂ ⟶ X)}

theorem GlobalTheory.CurveDer.fderiv_eq_sum (he : e ≫ π = 𝟙 S) (hc : IsHolTo Set.univ c) (h0 : c 0 = x ≫ e) (hπ : ∀ u, c u ≫ π = x)
    {T : S.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ T) {W : X.Opens} (hW : T ≤ e ⁻¹ᵁ W) (F : Γ(X, W)) {ι : Type} (s : Finset ι)
    (α : ι → Γ(S, T)) (W' : ι → X.Opens) (hW' : ∀ a, T ≤ e ⁻¹ᵁ W' a) (G : ∀ a, Γ(X, W' a))
    (H : Conormal.d he hW F = ∑ a ∈ s, α a • Conormal.d he (hW' a) (G a)) :
    fderiv ℂ (fun u => valAt' (c u) W F) 0 =
      ∑ a ∈ s, valAt' x T (α a) • fderiv ℂ (fun u => valAt' (c u) (W' a) (G a)) 0 := by sorry
