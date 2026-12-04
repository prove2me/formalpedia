-- Prove2me | Theorems.hex_7e.hex_d2.Thm_StrictBoundedRuns_arm_A_capacity
-- name    : StrictBoundedRuns.arm_A_capacity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:33:03.642624+00:00
-- url     : https://prove2.me/theorems/7ed20cf2-d8b4-5479-baf3-bb61cf27a20e
-- title:
--   Height capacity of a word with r runs of A
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word $w$ over $\{A,B\}$ is successful from $x$ (`Successful`) when $x\equiv 9 \pmod{10}$ and every letter is allowed along its walk; `walk w x` is the endpoint. Let $K(w)$ be the binary clock (`wordClock`: $11$ per $A$, $16$ per $B$), $P(w)$ the ternary clock ($7$ per $A$, $10$ per $B$), $N(w)$ the integer numerator of $w$ (`wordNumerator`), and $D(w)=2^{K(w)}-3^{P(w)}$ (`stammeringDenominator`). `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$, and $w^k$ (`repeatBlock`) is the $k$-fold concatenation.
--
--   **Theorem.** Let $\gamma=1+\log_2(2187/2048)/11$. If $w$ is successful from the natural number $x\ge1$ and has $r$ maximal $A$-runs (`countARuns w`), then, with $y$ the endpoint of the walk,
--
--   $$139\,y+189\ \le\ (139\,x+189)^{\,\gamma^{\,r}}.$$
--
--   The exponent depends only on the number of $A$-runs, not on the length of the word.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Theorem arm_A_capacity.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

namespace StrictBoundedRuns

theorem arm_A_capacity (w : List Letter) (x : ℕ)
    (h : Successful w x) (hx : 1 ≤ x) :
    (139 * (walk w x : ℝ) + 189) ≤
      (139 * (x : ℝ) + 189) ^ (gammaA ^ countARuns w) := by sorry

end StrictBoundedRuns
