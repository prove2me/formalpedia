-- Prove2me | Theorems.hex_9e.hex_48.Thm_GlobalTheory_CompanionTheory_PeriodLimit_cast_pair
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.cast_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:43.176795+00:00
-- url     : https://prove2.me/theorems/9e48de4f-2478-4296-90b1-6a707c1428e6
-- title:
--   Period Limit: cast pair
-- statement:
--   The Period Limit construction uses the cast pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L69-L72

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimit.cast_pair {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    star (fun k => (v k : ℝ)) ⬝ᵥ ((B.map (fun x : ℤ => (x : ℝ))) *ᵥ (fun k => (v k : ℝ)))
      = ((v ⬝ᵥ (B *ᵥ v) : ℤ) : ℝ) := by sorry
