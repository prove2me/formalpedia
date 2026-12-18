-- Prove2me | Theorems.hex_c8.hex_56.Thm_DemandTypeContracts_theorem_4_1
-- name    : DemandTypeContracts.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:39.38641+00:00
-- url     : https://prove2.me/theorems/c8567ffa-65e7-5d9b-8174-5f228a0a9032
-- title:
--   Theorem 4.1 — ASC has at most n(n+1)/2 critical values
-- statement:
--   For every positive number of actions, every ASC success-probability function (monotone, values in [0,1]) and every nonnegative cost vector, the set of critical values in (0,1) — the contract shares at which two best responses with different success probabilities tie — is finite and has at most n(n+1)/2 elements.
--
--   Differences from the source:
--   - generalization: O(n²) critical points → at most n(n+1)/2 critical values; reason: the proof on p. 17 bounds the increasing potential by exactly n(n+1)/2, which implies the printed O(n²) claim uniformly with constant 1
--   - reading: a success probability function f : 2^[n] → [0,1] (p. 6) → a monotone function with values in [0,1] (IsSuccessProbability); reason: the paper states on p. 7 that it focuses on monotone set functions; this is the standing universe of every result
-- source:
--   arXiv:2604.15125v1, Theorem 4.1, p. 15

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open MeasureTheory

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem 4.1, p. 15. -/
theorem theorem_4_1 :
    ∀ {n : ℕ}, 0 < n → ∀ (f : Valuation n) (c : Price n),
      IsSuccessProbability f → IsASC f → priceNonnegative c →
      (criticalValues f c).Finite ∧
        (criticalValues f c).ncard ≤ n * (n + 1) / 2 := by sorry

end DemandTypeContracts
