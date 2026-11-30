-- Prove2me | Theorems.hex_61.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_r1sExpLow_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sExpLow_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:24.213695+00:00
-- url     : https://prove2.me/theorems/61faefb7-1a16-583e-a9a8-d5adabc3e3db
-- title:
--   Formal Series Bounds: r1s Exp Low holds
-- statement:
--   The Formal Series Bounds construction uses the r1s Exp Low holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/R1sExpLowHolds.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/R1sExpLowHolds.lean#L12-L35

import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
import Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds SelfConjCharts MvPowerSeries

theorem Formalism.L2.FormalSeriesBounds.r1sExpLow_holds : ExpLowOrderTruncation := by sorry
