-- Prove2me | Theorems.hex_90.hex_06.Thm_Formalism_ExponentWindows_E_S1_back_cut
-- name    : Formalism.ExponentWindows.E.S1.back_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:29:31.772414+00:00
-- url     : https://prove2.me/theorems/90069cbc-d9a0-57ae-b44c-8eb26e381d92
-- title:
--   S1: back cut
-- statement:
--   The S1 construction uses the back cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L240-L241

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

theorem Formalism.ExponentWindows.E.S1.back_cut {c : ZMod n} (hc : c ∈ Cu.cuts) : back Cu c = 0 := by sorry
