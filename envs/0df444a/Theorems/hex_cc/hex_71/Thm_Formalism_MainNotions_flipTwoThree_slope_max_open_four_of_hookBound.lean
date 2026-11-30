-- Prove2me | Theorems.hex_cc.hex_71.Thm_Formalism_MainNotions_flipTwoThree_slope_max_open_four_of_hookBound
-- name    : Formalism.MainNotions.flipTwoThree.slope_max_open_four_of_hookBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:15:22.525053+00:00
-- url     : https://prove2.me/theorems/cc712c9a-b094-47d0-a0d0-0ee30554ac47
-- title:
--   flip Two Three: slope max open four of hook Bound
-- statement:
--   The flip Two Three construction uses the slope max open four of hook Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L229-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L229-L229

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.flipTwoThree.slope_max_open_four_of_hookBound (hH : HookBound) (D : D7) (hS : ShortDual D) (hG : SlopeMaxGiven D) : SlopeMaxOpenPart D 4 := by sorry
