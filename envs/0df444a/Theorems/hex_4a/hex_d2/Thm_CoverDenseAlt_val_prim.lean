-- Prove2me | Theorems.hex_4a.hex_d2.Thm_CoverDenseAlt_val_prim
-- name    : CoverDenseAlt.val_prim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:08.182155+00:00
-- url     : https://prove2.me/theorems/4ad2ae67-56ba-5acc-98dc-d93edf8af5f5
-- title:
--   Cover Dense Alt: val prim
-- statement:
--   The Cover Dense Alt construction uses the val prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/KillsOverOfSquareZeroIdeal.lean#L131-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/KillsOverOfSquareZeroIdeal.lean#L131-L171

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt
variable {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A A' : Type} [CommRing A] [CommRing A']
  {g : B →+* A} {g' : B →+* A'}
variable {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G} {Y : AddSubgroup X}
  {I : Ideal B}

theorem CoverDenseAlt.val_prim [IsMonHom u] (hI : I ^ 2 = ⊥) (hk : KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b))
    {U : S.Opens} (hU : IsAffineOpen U) (hb : ⊤ ≤ b ⁻¹ᵁ U) {W : G.left.Opens} (hW : IsAffineOpen W)
    (ho : ⊤ ≤ (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W) (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X)
    (hY : ∀ y ∈ Y, charVal t y = 1) (i₁ i₂ Δ : A →+* A') (e₁ : i₁.comp g = g') (e₂ : i₂.comp g = g')
    (e₃ : Δ.comp g = g') (hΔ : ∀ χ, Δ (charVal t χ) = i₁ (charVal t χ) * i₂ (charVal t χ)) (s : Γ(G.left, W)) :
    Δ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) + g' (val (A := B) (1 : Over.mk b ⟶ G).left W ho s) =
      i₁ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) +
        i₂ (val (A := A) (t ≫ u).left W (pt_in hI hk ho t hY) s) := by sorry
