-- Prove2me | Theorems.hex_7e.hex_14.Thm_Formalism_L2_FormalSeriesBounds_r1sHLin_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sHLin_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:16.795228+00:00
-- url     : https://prove2.me/theorems/7e141c04-b2dd-5d27-b7b3-e41dc6011a84
-- title:
--   Formal Series Bounds: r1s HLin holds
-- statement:
--   The Formal Series Bounds construction uses the r1s HLin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L238-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L238-L301

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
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
open Formalism.IncomingBounds
open SelfConjCharts MvPowerSeries

theorem Formalism.L2.FormalSeriesBounds.r1sHLin_holds : GaugeLeadingTermLinear := by sorry
