-- Prove2me | Theorems.hex_7c.hex_78.Thm_Formalism_ExponentWindows_E_S1_back_succ
-- name    : Formalism.ExponentWindows.E.S1.back_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:32:16.03548+00:00
-- url     : https://prove2.me/theorems/7c7841be-2802-40dc-9b0f-cd0b7c1daa03
-- title:
--   S1: back succ
-- statement:
--   The S1 construction uses the back succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L243-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L243-L254

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)

theorem Formalism.ExponentWindows.E.S1.back_succ {i : ZMod n} (hi : i ∉ Cu.cuts) : back Cu i = back Cu (i - 1) + 1 := by sorry
