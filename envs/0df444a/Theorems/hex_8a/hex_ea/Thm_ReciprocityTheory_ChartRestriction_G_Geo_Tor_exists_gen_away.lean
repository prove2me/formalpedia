-- Prove2me | Theorems.hex_8a.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_away
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:36.961884+00:00
-- url     : https://prove2.me/theorems/8aea64ee-c6be-5ee5-9263-84828f0578d0
-- title:
--   Tor: exists gen away
-- statement:
--   The Tor construction uses the exists gen away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L337-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L337-L392

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type} [CommRing B]
  {b : Base l B} {X : Scheme.{0}} {s : X ⟶ Sp B}
set_option maxHeartbeats 1000000

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_away (hS : SecBaseChangeAnySt) (hT : SecTwistSt) (o : Obj D l b s) {K : Type} [CommRing K] {x : Sp K ⟶ X}
    {t : SAB H (Sp K)} (n : SABMap t o.t x) (p : Ideal K) [p.IsPrime] : ∃ g ∉ p, ∀ (t' : SAB H (Sp (Localization.Away g)))
      (_ : SABMap t' t (spMap (algebraMap K _))), ∃ β : LB.Sec t'.PP.L, ∀ σ : LB.Sec t'.PP.L,
        ∃! a : Localization.Away g, ∀ i, σ.f i = constFn t'.G.hom _ a * β.f i := by sorry
