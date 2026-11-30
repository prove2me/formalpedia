-- Prove2me | Theorems.hex_69.hex_77.Thm_GlobalTheory_LvT_LevModel_inc_std
-- name    : GlobalTheory.LvT.LevModel.inc_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:22.093526+00:00
-- url     : https://prove2.me/theorems/6977fb4c-a52a-500a-b45d-85f791218484
-- title:
--   Lev Model: inc std
-- statement:
--   The Lev Model construction uses the inc std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L191-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L191-L245

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.LevModel.inc_std (a : Fin n) : (stdPair Lc a).Inc (actPP (dq Lc a) (stdPair Lc a)) := by sorry
