-- Prove2me | Theorems.hex_56.hex_aa.Thm_GlobalTheory_LvT_LevModel_dq_inv_mv
-- name    : GlobalTheory.LvT.LevModel.dq_inv_mv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:55:26.465054+00:00
-- url     : https://prove2.me/theorems/56aab947-27ad-512f-ad61-4acb631b3130
-- title:
--   Lev Model: dq inv mv
-- statement:
--   The Lev Model construction uses the dq inv mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L177-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L177-L184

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

theorem GlobalTheory.LvT.LevModel.dq_inv_mv (a : Fin n) (x : Fin n → Lc.K) (b : Fin n) :
    mvO (dq Lc a)⁻¹ x b = if b = a then (q : Lc.K) * x b else x b := by sorry
