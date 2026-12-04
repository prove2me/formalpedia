-- Prove2me | Theorems.hex_a8.hex_64.Thm_GlobalTheory_Fc_LgModel_largeBaseProperty_conditional
-- name    : GlobalTheory.Fc.LgModel.largeBaseProperty_conditional
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:11:17.216428+00:00
-- url     : https://prove2.me/theorems/a8643e49-fff3-5583-8c85-c5d420b26c54
-- title:
--   Lg Model: large Base Property conditional
-- statement:
--   The Lg Model construction uses the large Base Property conditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L111-L115

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}

theorem GlobalTheory.Fc.LgModel.largeBaseProperty_conditional : LargeBaseCondition KP Q fun K X f T c => LgAt KP Q R K → R K X f T c := by sorry
