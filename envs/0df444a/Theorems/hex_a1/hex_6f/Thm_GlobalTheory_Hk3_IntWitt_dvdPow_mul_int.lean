-- Prove2me | Theorems.hex_a1.hex_6f.Thm_GlobalTheory_Hk3_IntWitt_dvdPow_mul_int
-- name    : GlobalTheory.Hk3.IntWitt.dvdPow_mul_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:33:53.815152+00:00
-- url     : https://prove2.me/theorems/a16f0ec4-9aed-5f44-90e4-d8f209a856f2
-- title:
--   Int Witt: dvd Pow mul int
-- statement:
--   The Int Witt construction uses the dvd Pow mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DvdPowZeroIff.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DvdPowZeroIff.lean#L33-L35

import Mathlib
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWitt.dvdPow_mul_int {ϖ a c : L} {k : ℕ} (ha : DvdPow ϖ k a) (hc : c ∈ Formalism.UG.intL L) : DvdPow ϖ k (c * a) := by sorry
