-- Prove2me | Theorems.hex_77.hex_13.Thm_GlobalTheory_CompanionTheory_PeriodLimit_mulVec_eq_zero_of_pair
-- name    : GlobalTheory.CompanionTheory.PeriodLimit.mulVec_eq_zero_of_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:27.979715+00:00
-- url     : https://prove2.me/theorems/7713bafb-a61e-474b-ab11-8f14b080c721
-- title:
--   Period Limit: mul Vec eq zero of pair
-- statement:
--   The Period Limit construction uses the mul Vec eq zero of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MulVecEqZeroOfPair.lean#L80-L90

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

theorem GlobalTheory.CompanionTheory.PeriodLimit.mulVec_eq_zero_of_pair {g : ℕ} {B : Matrix (Fin g) (Fin g) ℤ}
    (h : (B.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) (h0 : v ⬝ᵥ (B *ᵥ v) = 0) :
    B *ᵥ v = 0 := by sorry
