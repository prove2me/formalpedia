-- Prove2me | Theorems.hex_81.hex_ee.Thm_Formalism_ExponentWindows_E_S1_phiIt_neg
-- name    : Formalism.ExponentWindows.E.S1.phiIt_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:40:13.775325+00:00
-- url     : https://prove2.me/theorems/81ee21b1-daba-4606-b16d-bc209eb635b4
-- title:
--   S1: phi It neg
-- statement:
--   The S1 construction uses the phi It neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L73-L74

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)

theorem Formalism.ExponentWindows.E.S1.phiIt_neg (i : ZMod n) (k : ℕ) (u : V) :
    L.phiIt i k (-u) = -L.phiIt i k u := by sorry
