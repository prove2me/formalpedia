-- Prove2me | Theorems.hex_aa.hex_44.Thm_Formalism_ExponentWindows_E_S1_Efun_idx
-- name    : Formalism.ExponentWindows.E.S1.Efun_idx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:27:54.109448+00:00
-- url     : https://prove2.me/theorems/aa44d529-6682-4563-901b-572801083f01
-- title:
--   S1: Efun idx
-- statement:
--   The S1 construction uses the Efun idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L306-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L306-L307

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
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)

theorem Formalism.ExponentWindows.E.S1.Efun_idx (i : ZMod n) :
    i = i - j - back Cu (i - j) + j + (back Cu (i - j) : ZMod n) := by sorry
