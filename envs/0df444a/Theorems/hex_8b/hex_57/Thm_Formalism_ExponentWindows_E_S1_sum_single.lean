-- Prove2me | Theorems.hex_8b.hex_57.Thm_Formalism_ExponentWindows_E_S1_sum_single
-- name    : Formalism.ExponentWindows.E.S1.sum_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:30:59.865203+00:00
-- url     : https://prove2.me/theorems/8b57539f-5735-429b-aa83-70161b2cc31a
-- title:
--   S1: sum single
-- statement:
--   The S1 construction uses the sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L338-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L338-L350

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

theorem Formalism.ExponentWindows.E.S1.sum_single (r : ZMod n → V) (i : ZMod n) :
    (∑ c ∈ Cu.cuts, (Pi.single (c + (j : ZMod n)) (r c) : ZMod n → V)) i
      = if i - (j : ZMod n) ∈ Cu.cuts then r (i - j) else 0 := by sorry
