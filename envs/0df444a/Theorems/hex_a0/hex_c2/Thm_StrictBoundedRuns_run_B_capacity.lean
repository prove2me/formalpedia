-- Prove2me | Theorems.hex_a0.hex_c2.Thm_StrictBoundedRuns_run_B_capacity
-- name    : StrictBoundedRuns.run_B_capacity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T17:33:21.355611+00:00
-- url     : https://prove2.me/theorems/a0c2cceb-6407-55ca-93af-03cb8dae829d
-- title:
--   Run capacity for B-runs
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word is successful from $x$ (`Successful`) when every letter is allowed along its walk (`walk`). An $A$-run of length $k$ is the word $A^k$, a $B$-run is $B^k$.
--
--   **Theorem.** If the run $B^k$ is successful from the natural number $x$ and ends at $y$ with $6487\,y>5103$, then
--
--   $$6487\,x-5103\ \le\ (6487\,y-5103)^{\,1+\log_3(65536/59049)/10}.$$
--
--   Read backwards, a long $B$-run can end only at a state whose shifted coordinate $6487y-5103$ is divisible by $3^{10k}$, so it can lower the logarithm of the height by at most a fixed factor per run.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR17.lean, sha256 9abab655c3ea1ad86dfddfb510a0e5cc1c2fde0d66ee5a6280af15b44c5eb428. Original formalization of this contribution; no external source. Theorem run_B_capacity.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns

theorem run_B_capacity (k x : ℕ)
    (h : Successful (List.replicate k Letter.B) x)
    (hpos : 5103 < 6487 * walk (List.replicate k Letter.B) x) :
    ((6487 * (x : ℤ) - 5103 : ℤ) : ℝ) ≤
      ((6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103 : ℤ) : ℝ) ^
        (1 + Real.logb 3 (65536 / 59049) / 10) := by sorry

end StrictBoundedRuns
