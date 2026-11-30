-- Prove2me | Theorems.hex_85.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_tw_of
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.TWM.tw_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:04:23.422561+00:00
-- url     : https://prove2.me/theorems/85837db8-0962-54a3-83cb-5c1a616f8c86
-- title:
--   TWM: tw of
-- statement:
--   The TWM construction uses the tw of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/TWMain.lean#L17-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/TWMain.lean#L17-L266

import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TWM
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing TWO SectionScalarValuation QForm
set_option maxHeartbeats 800000

theorem ReciprocityTheory.ChartRestriction.G.DVR.TWM.tw_of (hG : GlobalFnsSt) (hTW : TwistBCSpanStatement) (hVR : VRatioGtStatement) : TWStatement := by sorry
