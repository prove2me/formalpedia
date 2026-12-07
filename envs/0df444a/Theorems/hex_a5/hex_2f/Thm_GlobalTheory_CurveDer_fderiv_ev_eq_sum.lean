-- Prove2me | Theorems.hex_a5.hex_2f.Thm_GlobalTheory_CurveDer_fderiv_ev_eq_sum
-- name    : GlobalTheory.CurveDer.fderiv_ev_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:28:00.73456+00:00
-- url     : https://prove2.me/theorems/a52f1b77-5f63-5533-89f6-d24c89538151
-- title:
--   Curve Der: fderiv ev eq sum
-- statement:
--   The Curve Der construction uses the fderiv ev eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTranslationSectionSum.lean#L116-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTranslationSectionSum.lean#L116-L143

import Mathlib
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTranslationSectionSum
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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

theorem GlobalTheory.CurveDer.fderiv_ev_eq_sum : ∀ {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {σ : k →+* ℂ} (A : Over S) [GrpObj A] (g : ℕ)
    (cv : (Fin g → ℂ) → CxPts (A.hom ≫ p) σ) (hcv : ∀ u, (cv 0).1 ≫ A.hom = (cv u).1 ≫ A.hom),
    IsHolTo Set.univ (fun u => (cv u).1) →
    ∀ (W T : A.left.Opens) (hTW : T ≤ W) (F : Γ(A.left, W)), cv 0 ∈ ptsIn (A.hom ≫ p) σ T →
    ∀ (n : ℕ) (α : Fin n → Γ(A.left, T)) (W' : Fin n → (Limits.pullback A.hom A.hom).Opens)
      (hW' : ∀ a, T ≤ Limits.pullback.diagonal A.hom ⁻¹ᵁ W' a) (G : ∀ a, Γ(Limits.pullback A.hom A.hom, W' a)),
    GlobalTheory.Twist.resM (relCot A.hom) hTW (dRel A.hom W F) =
                 ∑ a, α a • GlobalTheory.Conormal.d (Limits.pullback.diagonal_fst A.hom) (hW' a) (G a) →
    fderiv ℂ (fun u => ev (A.hom ≫ p) σ W F (cv u)) 0 =
      ∑ a, ev (A.hom ≫ p) σ T (α a) (cv 0) •
        fderiv ℂ (fun u => ev _ σ (W' a) (G a) (GlobalTheory.RelCotAb.pairPt A (cv 0) (cv u) (hcv u))) 0 := by sorry
