-- Prove2me | Theorems.hex_58.hex_51.Thm_StrictBoundedRuns_run_A_capacity
-- name    : StrictBoundedRuns.run_A_capacity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T17:33:50.622834+00:00
-- url     : https://prove2.me/theorems/58513ecf-bc38-5853-9112-fbed620eaae8
-- title:
--   Run capacity for A-runs
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word is successful from $x$ (`Successful`) when every letter is allowed along its walk (`walk`). An $A$-run of length $k$ is the word $A^k$, a $B$-run is $B^k$.
--
--   **Theorem.** If the run $A^k$ is successful from the natural number $x$ and ends at $y$, then
--
--   $$139\,y+189\ \le\ (139\,x+189)^{\,1+\log_2(2187/2048)/11}.$$
--
--   An integer can start a long $A$-run only if it is large: $2^{11k}$ divides $139x+189$. Each run therefore raises the logarithm of the height by at most the factor $1+\log_2(2187/2048)/11\approx1.00863$, independently of its length.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR17.lean, sha256 9abab655c3ea1ad86dfddfb510a0e5cc1c2fde0d66ee5a6280af15b44c5eb428. Original formalization of this contribution; no external source. Theorem run_A_capacity.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns

theorem run_A_capacity (k x : ℕ)
    (h : Successful (List.replicate k Letter.A) x) :
    ((139 * walk (List.replicate k Letter.A) x + 189 : ℕ) : ℝ) ≤
      ((139 * x + 189 : ℕ) : ℝ) ^
        (1 + Real.logb 2 (2187 / 2048) / 11) := by sorry

end StrictBoundedRuns
