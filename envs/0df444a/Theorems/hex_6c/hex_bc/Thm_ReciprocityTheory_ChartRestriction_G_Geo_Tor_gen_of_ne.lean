-- Prove2me | Theorems.hex_6c.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_ne
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:06.25375+00:00
-- url     : https://prove2.me/theorems/6cbc26b9-0646-5a26-9a6d-88f5494830af
-- title:
--   Tor: gen of ne
-- statement:
--   The Tor construction uses the gen of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L231-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L231-L333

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
set_option maxHeartbeats 2000000

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_of_ne (hT : SecTwistSt) (o : Obj D l b s) {K : Type} [CommRing K] {x : Sp K ⟶ X} {t' : SAB H (Sp K)}
    (n : SABMap t' o.t x) (σ' : LB.Sec t'.PP.L) (hne₀ : ∀ (k : Type) [Field k] (χ : K →+* k) (t₂ : SAB H (Sp k))
      (m₂ : SABMap t₂ t' (spMap χ)), ¬ ∀ y j, m₂.φ y ∈ t'.PP.L.U j → gs m₂.φ y _ (σ'.f j) = 0) (s' : LB.Sec t'.PP.L) :
    ∃! a : K, ∀ i, s'.f i = constFn t'.G.hom _ a * σ'.f i := by sorry
