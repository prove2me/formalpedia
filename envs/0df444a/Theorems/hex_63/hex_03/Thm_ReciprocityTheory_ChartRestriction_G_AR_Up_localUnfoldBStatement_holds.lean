-- Prove2me | Theorems.hex_63.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_localUnfoldBStatement_holds
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.localUnfoldBStatement_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:49.103188+00:00
-- url     : https://prove2.me/theorems/6303a6e3-fad1-5248-9dc1-2afc5cf8bacd
-- title:
--   Up: local Unfold BStatement holds
-- statement:
--   The Up construction uses the local Unfold BStatement holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/LocalUnfoldBStatementHolds.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/LocalUnfoldBStatementHolds.lean#L15-L16

import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_db.hex_00.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldStatementPf
import Definitions.hex_09.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPf
import Definitions.hex_9b.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPf
import Definitions.hex_b6.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivCoreUpPf
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.localUnfoldBStatement_holds : LocalUnfoldBStatement (E := E) := by sorry
