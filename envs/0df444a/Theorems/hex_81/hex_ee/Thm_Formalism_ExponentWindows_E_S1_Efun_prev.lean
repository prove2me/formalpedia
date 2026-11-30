-- Prove2me | Theorems.hex_81.hex_ee.Thm_Formalism_ExponentWindows_E_S1_Efun_prev
-- name    : Formalism.ExponentWindows.E.S1.Efun_prev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:30:01.045343+00:00
-- url     : https://prove2.me/theorems/81ee9230-126a-4237-86b2-b7df09fea2ac
-- title:
--   S1: Efun prev
-- statement:
--   The S1 construction uses the Efun prev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L294-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L294-L304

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

theorem Formalism.ExponentWindows.E.S1.Efun_prev {c : ZMod n} (hc : c ∈ Cu.cuts) :
    L.φ (c + j) (Efun Cu L j R (c + j - 1))
      = L.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c) (R (c - (Cu.ell c : ZMod n))) := by sorry
