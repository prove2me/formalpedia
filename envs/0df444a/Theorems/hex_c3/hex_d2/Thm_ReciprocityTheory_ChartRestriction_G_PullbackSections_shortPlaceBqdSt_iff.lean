-- Prove2me | Theorems.hex_c3.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortPlaceBqdSt_iff
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceBqdSt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:50.925495+00:00
-- url     : https://prove2.me/theorems/c3d2360a-0044-5277-9458-31dd7566b37b
-- title:
--   Pullback Sections: short Place Bqd St iff
-- statement:
--   The Pullback Sections construction uses the short Place Bqd St iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L312-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/ShortPlaceB.lean#L312-L317

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceBqdSt_iff : ShortPlaceBqdSt ↔ ∀ D, ShortPlaceBqdAt D := by sorry
