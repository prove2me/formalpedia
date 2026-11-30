-- Prove2me | Theorems.hex_58.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pmaps_pullCongr
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.pmaps_pullCongr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:07:04.447171+00:00
-- url     : https://prove2.me/theorems/581a6061-664c-4a97-b319-808612eb5053
-- title:
--   Tor: pmaps pull Congr
-- statement:
--   The Tor construction uses the pmaps pull Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L188-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ToStkAInjective.lean#L188-L192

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

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.pmaps_pullCongr {L : LB X} {L' : LB X'} {F F' : X' ⟶ X} (h : F = F') {w : LB.Iso L' (L.pull F)} {K : Type}
    [Fintype K] {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb L' φ' ε)}
    {t : LB.Gen (LB.LinComb L φ ε)} {e : Y' ⟶ Y} (H : PMaps w φ' φ ε a t e) : PMaps (pullCongr h w) φ' φ ε a t e := by sorry
