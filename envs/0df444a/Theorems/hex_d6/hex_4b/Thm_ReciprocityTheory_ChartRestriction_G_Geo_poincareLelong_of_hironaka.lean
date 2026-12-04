-- Prove2me | Theorems.hex_d6.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_poincareLelong_of_hironaka
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_hironaka
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:50:32.913507+00:00
-- url     : https://prove2.me/theorems/d64b737a-74dc-55e7-a365-d17694be8318
-- title:
--   Geo: poincare Lelong of hironaka
-- statement:
--   The Geo construction uses the poincare Lelong of hironaka property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterHironaka.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterHironaka.lean#L20-L21

import Definitions.hex_76.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterResExists
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable (h : ReciprocityTheory.AnForm.R.FinalTheorems.GFLogStC ∧ ReciprocityTheory.AnForm.R.FinalTheorems.FinTypeQE)
include h

theorem ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_hironaka (hPush : ResDivPushStatement) : ArithmeticPoincareLelongFormula := by sorry
