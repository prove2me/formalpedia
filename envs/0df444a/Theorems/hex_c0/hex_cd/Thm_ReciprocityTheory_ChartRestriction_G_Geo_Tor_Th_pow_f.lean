-- Prove2me | Theorems.hex_c0.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_pow_f
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.pow_f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:45:21.50019+00:00
-- url     : https://prove2.me/theorems/c0cdd413-53c6-46dd-96c2-821507632c93
-- title:
--   Th: pow f
-- statement:
--   The Th construction uses the pow f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L39-L42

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

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.Th.pow_f (g : Th A U) (n : ℕ) (y : A) : (g ^ n).f y = ∏ j ∈ Finset.range n, g.f (y * g.x ^ j) := by sorry
