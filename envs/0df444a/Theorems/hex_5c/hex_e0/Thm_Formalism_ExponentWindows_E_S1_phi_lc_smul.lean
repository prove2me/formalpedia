-- Prove2me | Theorems.hex_5c.hex_e0.Thm_Formalism_ExponentWindows_E_S1_phi_lc_smul
-- name    : Formalism.ExponentWindows.E.S1.phi_lc_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:49:55.33253+00:00
-- url     : https://prove2.me/theorems/5ce0ab2f-2c17-4673-8777-3f0b28aab357
-- title:
--   S1: phi lc smul
-- statement:
--   The S1 construction uses the phi lc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L86-L88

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

theorem Formalism.ExponentWindows.E.S1.phi_lc_smul (i : ZMod n) (s : ℕ) (v : V) :
    L.φ i (B.lc ^ s • v) = B.lc ^ s • L.φ i v := by sorry
