-- Prove2me | Theorems.hex_55.hex_9d.Thm_GlobalTheory_LocalEmb_correction
-- name    : GlobalTheory.LocalEmb.correction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:33:11.73633+00:00
-- url     : https://prove2.me/theorems/559d90ee-e417-5078-8a65-8e86d618c272
-- title:
--   Local Emb: correction
-- statement:
--   The Local Emb construction uses the correction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsProjectiveOfFormalEmbedding.lean#L108-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsProjectiveOfFormalEmbedding.lean#L108-L173

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_0d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElement
import Definitions.hex_be.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbedding
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveOfFormalEmbedding
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LocalEmb
open MvPolynomial GlobalTheory.Unif.PolyStep GlobalTheory.Unif.FormalEmb GlobalTheory.MorAlg

theorem GlobalTheory.LocalEmb.correction {V σ : Type} [CommRing V] [IsNoetherianRing V] {M J₁ : Ideal V} (hM : M.IsMaximal)
    (hJ₁ : J₁ ≤ M) (N : ℕ) {X₀ X₁ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (CommRingCat.of (V ⧸ M)))
    (f₁ : X₁ ⟶ Spec (CommRingCat.of (V ⧸ J₁))) {H₀ : LB X₀} {H₁ : LB X₁} {s₀ : σ → LB.Sec H₀} {s₁ : σ → LB.Sec H₁}
    (hH₀ : H₀.IsLB) (hH₁ : H₁.IsLB) {t : ℕ}
    (ht : ∀ τ : LB.Sec (pw H₀ t), ∃ F : MvPolynomial σ (V ⧸ M), F.IsHomogeneous t ∧
      ∀ k : H₀.ι, τ.f k = eval₂Hom (cst f₀ (H₀.U k)) (fun j => (s₀ j).f k) F)
    {F : MvPolynomial σ V} (hF : F.IsHomogeneous t) (hF0 : F ∈ vanIdeal (f₁ ≫ quo J₁) s₁) (J : Ideal V) :
    ∀ (h₁ : J ≤ J₁), M ^ N ≤ J → M * J₁ ≤ J → ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (V ⧸ J)))
      (j₀ : X₀ ⟶ X) (β : X₁ ⟶ X), Flat f → IsPullback j₀ f₀ f (fac (h₁.trans hJ₁)) → IsPullback β f₁ f (fac h₁) →
      ∀ (H : LB X) (s : σ → LB.Sec H), H.IsLB → IsPull j₀ s s₀ → IsPull β s s₁ →
      ∃ G ∈ J₁ • homogeneousSubmodule σ V t, F - G ∈ vanIdeal (f ≫ quo J) s := by sorry
