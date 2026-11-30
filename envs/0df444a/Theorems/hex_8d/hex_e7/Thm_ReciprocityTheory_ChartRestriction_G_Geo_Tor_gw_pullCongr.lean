-- Prove2me | Theorems.hex_8d.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gw_pullCongr
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw_pullCongr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:08:13.753912+00:00
-- url     : https://prove2.me/theorems/8de7cbc6-0ff0-4b2b-b377-765c8e5000fd
-- title:
--   Tor: gw pull Congr
-- statement:
--   The Tor construction uses the gw pull Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L178-L181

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
variable {X X' Y Y' Y'' : Scheme.{0}}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.gw_pullCongr {L : LB X} {L' : LB X'} {F F' : X' ⟶ X} (h : F = F') (w : LB.Iso L' (L.pull F)) {Z : Scheme.{0}}
    (f : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι) : gw (pullCongr h w) f z j k = gw w f z j k := by sorry
