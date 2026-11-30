-- Prove2me | Theorems.hex_66.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_commute_of
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.commute_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:12.129246+00:00
-- url     : https://prove2.me/theorems/66c57a83-4007-5198-a8f8-d03bcd6a7fb8
-- title:
--   Th: commute of
-- statement:
--   The Th construction uses the commute of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L103-L114

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {ν ν' : A → U} {N : ℕ} {g h : Th A U}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.commute_of {θ : A → A → A → U} (C : IsCub θ) {k : ℕ} (hg : g.x ^ k = 1) (hh : h.x ^ k = 1)
    (eg : ∀ y, g.f y = g.f 1 * cubN θ k 1 g.x y) (eh : ∀ y, h.f y = h.f 1 * cubN θ k 1 h.x y)
    (e : cubN θ k 1 g.x h.x = cubN θ k 1 h.x g.x) : Commute g h := by sorry
