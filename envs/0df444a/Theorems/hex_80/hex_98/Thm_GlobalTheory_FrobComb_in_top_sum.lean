-- Prove2me | Theorems.hex_80.hex_98.Thm_GlobalTheory_FrobComb_in_top_sum
-- name    : GlobalTheory.FrobComb.in_top_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:31.051321+00:00
-- url     : https://prove2.me/theorems/8098767a-9932-5101-8f31-199d0d5b7d7f
-- title:
--   Frob Comb: in top sum
-- statement:
--   The Frob Comb construction uses the in top sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLinearCombinationZeroLeftAinfFrame.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLinearCombinationZeroLeftAinfFrame.lean#L13-L20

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

theorem GlobalTheory.FrobComb.in_top_sum {ι : Type} [Fintype ι] (c : ι → B) (g : ι → MvPowerSeries σ Q)
    (hg : ∀ i, In (⊤ : Ideal B) (g i)) :
    In (⊤ : Ideal B) (∑ i, algebraMap B Q (c i) • g i) := by sorry
