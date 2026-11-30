-- Prove2me | Theorems.hex_60.hex_99.Thm_Formalism_ExponentWindows_E_S1_phiIt_pull
-- name    : Formalism.ExponentWindows.E.S1.phiIt_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:01.455121+00:00
-- url     : https://prove2.me/theorems/60991aaa-fab5-4cac-8b13-aeb41746a97e
-- title:
--   S1: phi It pull
-- statement:
--   The S1 construction uses the phi It pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L112-L122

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

theorem Formalism.ExponentWindows.E.S1.phiIt_pull (c i' : ZMod n) (a b : ℕ) (h : i' = c + (a : ZMod n)) {v : V}
    (hv : v ∈ L.pull c a) : L.phiIt i' b v ∈ L.pull c (a + b) := by sorry
