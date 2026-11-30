-- Prove2me | Theorems.hex_74.hex_05.Thm_Formalism_ExponentWindows_E_S1_back_prev
-- name    : Formalism.ExponentWindows.E.S1.back_prev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:19:44.838393+00:00
-- url     : https://prove2.me/theorems/7405ba77-fbbb-404b-aa52-a39ff64509ac
-- title:
--   S1: back prev
-- statement:
--   The S1 construction uses the back prev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L256-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L256-L269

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

theorem Formalism.ExponentWindows.E.S1.back_prev {c : ZMod n} (hc : c ∈ Cu.cuts) : back Cu (c - 1) + 1 = Cu.ell c := by sorry
