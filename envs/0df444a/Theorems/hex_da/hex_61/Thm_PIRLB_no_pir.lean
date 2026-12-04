-- Prove2me | Theorems.hex_da.hex_61.Thm_PIRLB_no_pir
-- name    : PIRLB.no_pir
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:36.753902+00:00
-- url     : https://prove2.me/theorems/da618454-2264-5768-8308-7618483c5dc8
-- title:
--   Computation lower bound for PIR with preprocessing
-- statement:
--   There is $N$ such that the following holds for all $n \ge N$ and all $k, s, t, q$, $\varepsilon$, $\delta$ with
--
--   $$
--   27 s \le k \le 0.19 n,\qquad 1000\log_2 n \le k,\qquad 2t \le n,\qquad \varepsilon \ge 2^{4-s},\qquad \delta \le \varepsilon/3 .
--   $$
--
--   No scheme with parameters $(n,k,s)$ and an oracle-free encoding, whose server view fits in $t$ bits and whose server makes at most $q$ oracle queries online, is both $\varepsilon$-correct and $\delta$-private against adversaries making at most $q$ oracle queries.
--
--   In words: answering $k = \Theta(s)$ queries with an $s$-bit client state needs more than $n/2$ bits of online communication plus server oracle queries. Since the adversary budget is the server's own query count, this also rules out weak PIR, and reading the view bound as communication plus server query bits it gives the communication lower bound for schemes with few server oracle queries.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem no_pir : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε δ : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε → δ ≤ ε / 3 →
    P.OracleFree → P.ViewBits t → P.SrvQueries q → P.Correct ε → ¬ P.Private δ q := by
  sorry

end PIRLB
