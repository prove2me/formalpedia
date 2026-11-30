-- Prove2me | Theorems.hex_b4.hex_10.Thm_GlobalTheory_T_abel_summation_bound
-- name    : GlobalTheory.T.abel_summation_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:12:58.666326+00:00
-- url     : https://prove2.me/theorems/b4105489-9bd1-4646-be8d-a72007eeab54
-- title:
--   T: abel summation bound
-- statement:
--   The T construction uses the abel summation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBoundStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBoundStatement.lean#L5-L6

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
import Definitions.hex_79.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abel_summation_bound : ∀ (N : ℕ) (a D : Fin N → ℝ) (Up Lo Cc : ℝ), 0 ≤ Up → 0 ≤ Lo → 0 ≤ Cc → (∀ p q, p ≤ q → a q ≤ a p) → (∀ p, |a p| ≤ 2) → (∀ p : Fin N, (p : ℕ) + 1 < N → -Lo ≤ -∑ k ∈ Finset.Iic p, D k ∧ -∑ k ∈ Finset.Iic p, D k ≤ Up) → (∀ p : Fin N, (p : ℕ) + 1 = N → |∑ k ∈ Finset.Iic p, D k| ≤ Cc) → -(4 * Lo + 2 * Cc) ≤ ∑ p, -a p * D p ∧ ∑ p, -a p * D p ≤ 4 * Up + 2 * Cc := by sorry
