-- Prove2me | Theorems.hex_66.hex_61.Thm_SheetDecomposition_Cov_point_of_root
-- name    : SheetDecomposition.Cov.point_of_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:37.670894+00:00
-- url     : https://prove2.me/theorems/6661e86a-ddd1-5c14-a6f8-9c953c954636
-- title:
--   Cov: point of root
-- statement:
--   The Cov construction uses the point of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L62-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRoots.lean#L62-L104

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}

theorem SheetDecomposition.Cov.point_of_root (hξ : IsCptGen ξ) (hall : ∀ q : X, genPt ξ ⤳ q) (hdom : ξ ≫ f = spMap fn ≫ ξ₀)
    {U U₀ : Y.Opens} (hU₀ : IsAffineOpen U₀) (hU : U ≤ U₀) (h₀ : centre ξ₀ ∈ U) {W : X.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ f ⁻¹ᵁ U₀) (h : centre ξ ∈ W) (θ : Ω)
    (hr : ∀ a, ∃ G : Γ(Y, U)[X], eval₂ (fn.comp (val ξ₀ U h₀)) θ G = val ξ W h a) (p : Sp ℂ ⟶ Y)
    (hp : centre p ∈ U) (θ₀ : ℂ)
    (key : ∀ G : Γ(Y, U)[X], eval₂ (fn.comp (val ξ₀ U h₀)) θ G = 0 → eval₂ (val p U hp) θ₀ G = 0) :
    ∃ z : Sp ℂ ⟶ X, centre z ∈ W ∧ z ≫ f = p ∧ ∀ G : Γ(Y, U)[X],
      eval₂ (fn.comp (val ξ₀ U h₀)) θ G ∈ regAt ξ ⟨centre z, hall _⟩ →
        ValAt ξ z (eval₂ (fn.comp (val ξ₀ U h₀)) θ G) (eval₂ (val p U hp) θ₀ G) := by sorry
