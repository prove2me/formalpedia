-- Prove2me | Theorems.hex_4f.hex_a5.Thm_GlobalTheory_CompanionTheory_PeriodLimit_pair_nonneg
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.pair_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:50.862951+00:00
-- url     : https://prove2.me/theorems/4fa54d53-3869-4808-8b40-95198e7ddeb7
-- title:
--   Period Limit: pair nonneg
-- statement:
--   The Period Limit construction uses the pair nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L74-L78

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

theorem GlobalTheory.CompanionTheory.PeriodLimit.pair_nonneg {g : ℕ} {B : Matrix (Fin g) (Fin g) ℤ}
    (h : (B.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) : 0 ≤ v ⬝ᵥ (B *ᵥ v) := by sorry
