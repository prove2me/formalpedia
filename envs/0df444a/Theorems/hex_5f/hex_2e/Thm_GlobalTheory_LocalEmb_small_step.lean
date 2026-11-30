-- Prove2me | Theorems.hex_5f.hex_2e.Thm_GlobalTheory_LocalEmb_small_step
-- name    : GlobalTheory.LocalEmb.small_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:34:53.761204+00:00
-- url     : https://prove2.me/theorems/5f2ef904-8347-5f00-903b-3124c3eb990e
-- title:
--   Local Emb: small step
-- statement:
--   The Local Emb construction uses the small step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsProjectiveOfFormalEmbedding.lean#L22-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsProjectiveOfFormalEmbedding.lean#L22-L62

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

theorem GlobalTheory.LocalEmb.small_step {V A A₀ A' σ : Type} [CommRing V] [CommRing A] [CommRing A₀] [CommRing A'] (q : V →+* A)
    (g₀ : A →+* A₀) (g' : A →+* A') (a : V) (hq : Function.Surjective q) (hg₀ : Function.Surjective g₀)
    (hg' : Function.Surjective g') (hn : IsNilpotent (RingHom.ker g₀)) (hk : RingHom.ker g' = Ideal.span {q a})
    (ha₀ : q a ∈ RingHom.ker g₀) (ha : ∀ x, q a * x = 0 ↔ x ∈ RingHom.ker g₀) {X X₀ X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of A)} {f₀ : X₀ ⟶ Spec (CommRingCat.of A₀)} {f' : X' ⟶ Spec (CommRingCat.of A')}
    {j₀ : X₀ ⟶ X} {β : X' ⟶ X} (hf : Flat f) (P₀ : IsPullback j₀ f₀ f (Spec.map (CommRingCat.ofHom g₀)))
    (P' : IsPullback β f' f (Spec.map (CommRingCat.ofHom g'))) {H : LB X} {H₀ : LB X₀} {H' : LB X'}
    {s : σ → LB.Sec H} {s₀ : σ → LB.Sec H₀} {s' : σ → LB.Sec H'} (hH : H.IsLB) (hH₀ : H₀.IsLB) (hH' : H'.IsLB)
    (h₀ : IsPull j₀ s s₀) (h' : IsPull β s s') {t : ℕ}
    (ht : ∀ τ : LB.Sec (pw H₀ t), ∃ F : MvPolynomial σ A₀, F.IsHomogeneous t ∧
      ∀ k : H₀.ι, τ.f k = eval₂Hom (cst f₀ (H₀.U k)) (fun j => (s₀ j).f k) F)
    {F : MvPolynomial σ V} (hF : F.IsHomogeneous t)
    (hF0 : F ∈ vanIdeal (β ≫ f ≫ Spec.map (CommRingCat.ofHom q)) s') :
    ∃ G : MvPolynomial σ V, G.IsHomogeneous t ∧ F - C a * G ∈ vanIdeal (f ≫ Spec.map (CommRingCat.ofHom q)) s := by sorry
