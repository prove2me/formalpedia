-- Prove2me | Theorems.hex_93.hex_1c.Thm_GlobalTheory_DPSeries_hasPDiv_add
-- name    : GlobalTheory.DPSeries.hasPDiv_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:40:29.362015+00:00
-- url     : https://prove2.me/theorems/931c7812-5001-559a-91e7-cc65972f2c21
-- title:
--   DPSeries: has PDiv add
-- statement:
--   The DPSeries construction uses the has PDiv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesCoeffsInIdealPowEqFactorialMul.lean#L49-L57

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesCoeffsInIdealPowEqFactorialMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DPSeries
variable {B : Type} [CommRing B] {τ : Type}
variable (p : ℕ) (J : Ideal B)
variable {p J}

theorem GlobalTheory.DPSeries.hasPDiv_add (hp : p.Prime) {a b : MvPowerSeries τ B} (ha : HasPDiv p J a)
    (hb : HasPDiv p J b) : HasPDiv p J (a + b) := by sorry
