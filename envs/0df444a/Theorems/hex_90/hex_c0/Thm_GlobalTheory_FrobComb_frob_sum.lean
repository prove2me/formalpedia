-- Prove2me | Theorems.hex_90.hex_c0.Thm_GlobalTheory_FrobComb_frob_sum
-- name    : GlobalTheory.FrobComb.frob_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:25.072953+00:00
-- url     : https://prove2.me/theorems/90c0ce1a-33ff-5e15-828d-c0b9985c0bd8
-- title:
--   Frob Comb: frob sum
-- statement:
--   The Frob Comb construction uses the frob sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLinearCombinationZeroLeftAinfFrame.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLinearCombinationZeroLeftAinfFrame.lean#L22-L28

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_84.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLinearCombinationZeroLeftAinfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobComb
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}

theorem GlobalTheory.FrobComb.frob_sum (p : ℕ) (hp : p ≠ 0) (s : Q →+* Q) {ι : Type} [Fintype ι] (c : ι → Q)
    (f : ι → MvPowerSeries σ Q) :
    frob p s (∑ i, c i • f i) = ∑ i, s (c i) • frob p s (f i) := by sorry
