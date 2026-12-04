-- Prove2me | Theorems.hex_a2.hex_12.Thm_StrictBoundedRuns_macroscopic_run_corollary
-- name    : StrictBoundedRuns.macroscopic_run_corollary
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:33:05.614055+00:00
-- url     : https://prove2.me/theorems/a2129775-0a71-5b7b-9328-aaabb98414ce
-- title:
--   A macroscopic run of one letter forces a large starting height
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word $w$ over $\{A,B\}$ is successful from $x$ (`Successful`) when $x\equiv 9 \pmod{10}$ and every letter is allowed along its walk; `walk w x` is the endpoint. Let $K(w)$ be the binary clock (`wordClock`: $11$ per $A$, $16$ per $B$), $P(w)$ the ternary clock ($7$ per $A$, $10$ per $B$), $N(w)$ the integer numerator of $w$ (`wordNumerator`), and $D(w)=2^{K(w)}-3^{P(w)}$ (`stammeringDenominator`). `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$, and $w^k$ (`repeatBlock`) is the $k$-fold concatenation.
--
--   **Theorem.** Let $w=u\,a^k\,v$ (`repeatWord k a` is $a^k$) be successful from the natural number $x\ge1$, where $a$ is a letter, and write $b_a$ for its binary clock ($11$ for $A$, $16$ for $B$). If $b_a\,k\ \ge\ \tfrac{13}{1000}\,K(w)$, then
--
--   $$\tfrac{25}{5867}\,K(w)-14\ \le\ \log_2 x.$$
--
--   So a run of one letter occupying a fixed positive proportion of the binary clock of a successful word forces the start to grow linearly in the clock.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Theorem macroscopic_run_corollary.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

namespace StrictBoundedRuns

theorem macroscopic_run_corollary
    (w u v : List Letter) (a : Letter) (k x : ℕ)
    (hw : w = u ++ (repeatWord k a ++ v))
    (hs : Successful w x) (hx : 1 ≤ x)
    (hlarge : (13 / 1000 : ℝ) * (wordClock w : ℝ) ≤
      ((bitClock a * k : ℕ) : ℝ)) :
    (25 / 5867 : ℝ) * (wordClock w : ℝ) - 14 ≤ Real.logb 2 (x : ℝ) := by sorry

end StrictBoundedRuns
