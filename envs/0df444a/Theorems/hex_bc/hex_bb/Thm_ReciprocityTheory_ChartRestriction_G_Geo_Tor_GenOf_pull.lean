-- Prove2me | Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:59:35.77693+00:00
-- url     : https://prove2.me/theorems/bcbba798-c558-4436-97ef-9d836d38d6e1
-- title:
--   Gen Of: pull
-- statement:
--   The Gen Of construction uses the pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsPullSnd.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExistsPullSnd.lean#L40-L43

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.pull (a : GenOf M F) (r : Y' ⟶ Y) : GenOf M fun U _ h => F U fun q => h (r ≫ q) := by sorry
