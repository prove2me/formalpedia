-- Prove2me | Theorems.hex_72.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_phi_pull
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_phi_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:30.102433+00:00
-- url     : https://prove2.me/theorems/722ddf41-b2b7-5d5e-ac1b-7036c9387d84
-- title:
--   Tor: exists phi pull
-- statement:
--   The Tor construction uses the exists phi pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L205-L212

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {k : ℤ}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_phi_pull {T T' : Over S} (σ : T' ⟶ T) (θ : ThetaGrp A L k T) :
    ∃ φ' : LB.Gen (thetaLB A L k (σ ≫ θ.pt)), φ'.IsGen ∧ ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z)
      (j : Fin 2 → L.ι), r z ∈ LB.wchart L ![(snd T' A).left, (translPt A (σ ≫ θ.pt)).left] j →
        gm r z (LB.wchart L ![(snd T' A).left, (translPt A (σ ≫ θ.pt)).left] j) (φ'.s j) =
          gm (r ≫ (σ ▷ A).left) z (LB.wchart L ![(snd T A).left, (translPt A θ.pt).left] j) (θ.φ.s j) := by sorry
