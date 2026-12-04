-- Prove2me | Theorems.hex_ac.hex_78.Thm_PIRLB_dual_pir_bound
-- name    : PIRLB.dual_pir_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:16.447687+00:00
-- url     : https://prove2.me/theorems/ac78bc36-9780-5ca2-98bf-c16bc9ad6766
-- title:
--   Dual PIR success bound
-- statement:
--   There is $N$ such that for all $n \ge N$ and all $t, k, h$ with $2t \le n$ and $1000 \log_2 n \le k \le 0.19 n$, every $(n,k,t,h)$-dual PIR satisfies
--
--   $$
--   \Pr[R = D[Q]] \;\le\; 2^{h - 0.15 k}.
--   $$
--
--   So no dual PIR with a hint much shorter than $k$ succeeds with non-negligible probability. Shared randomness, which models any oracle independent of the database and the batch, does not help.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem dual_pir_bound : ∃ N : ℕ, ∀ n ≥ N, ∀ t k h : ℕ, 2 * t ≤ n →
    1000 * Real.logb 2 n ≤ k → (k : ℝ) ≤ 0.19 * n →
    ∀ T : DualPIR n k t h, T.success ≤ (2 : ℝ) ^ ((h : ℝ) - 0.15 * k) := by
  sorry

end PIRLB
