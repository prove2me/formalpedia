-- Prove2me | Theorems.hex_5a.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thick_map_eq
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.thick_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:43:48.414512+00:00
-- url     : https://prove2.me/theorems/5a75e4e9-59e4-421a-8882-64533779198e
-- title:
--   Tor: thick map eq
-- statement:
--   The Tor construction uses the thick map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L228-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L228-L250

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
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
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.thick_map_eq {R : Type} [CommRing R] {I : Ideal R} {n : ℕ} {G G' : Over (Sp R)} (ψ : G ⟶ G')
    (h : (Out.thickObj R I n G).left ⟶ (Out.thickObj R I n G').left)
    (hh : h ≫ (Out.fstG I n G').left = (Out.fstG I n G).left ≫ ψ.left) :
    h = ((Over.pullback (Out.thick R I n)).map ψ).left := by sorry
