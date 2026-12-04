-- Prove2me | Theorems.hex_6b.hex_02.Thm_StrictBoundedRuns_periodicWindow_prefix_bound_guarded
-- name    : StrictBoundedRuns.periodicWindow_prefix_bound_guarded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:33:05.61258+00:00
-- url     : https://prove2.me/theorems/6b02c793-432b-58d3-88e7-b9c93b50b994
-- title:
--   A powered word with a prefix forces a large defect
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word $w$ over $\{A,B\}$ is successful from $x$ (`Successful`) when $x\equiv 9 \pmod{10}$ and every letter is allowed along its walk; `walk w x` is the endpoint. Let $K(w)$ be the binary clock (`wordClock`: $11$ per $A$, $16$ per $B$), $P(w)$ the ternary clock ($7$ per $A$, $10$ per $B$), $N(w)$ the integer numerator of $w$ (`wordNumerator`), and $D(w)=2^{K(w)}-3^{P(w)}$ (`stammeringDenominator`). `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$, and $w^k$ (`repeatBlock`) is the $k$-fold concatenation.
--
--   **Theorem.** Let $t,u$ be words with $tu$ nonempty and $k$ a natural number, and let $z=tu$. Suppose $z^k t$ is successful from the natural number $x$ and a further letter $a$ is allowed at its endpoint. If $D(z)\,x\neq N(z)$, then
--
--   $$2^{\,K(z^k t)+11}\ \le\ \big|D(z)\,x-N(z)\big|.$$
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Theorem periodicWindow_prefix_bound_guarded.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

namespace StrictBoundedRuns

theorem periodicWindow_prefix_bound_guarded
    (t u : List Letter) (k x : ℕ) (a : Letter) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hg : Guard a (walk (repeatBlock (t ++ u) k ++ t) x))
    (hne : stammeringDenominator (t ++ u) * (x : ℤ) ≠
      (wordNumerator (t ++ u) : ℤ)) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 11) ≤
      |stammeringDenominator (t ++ u) * (x : ℤ) - (wordNumerator (t ++ u) : ℤ)| := by sorry

end StrictBoundedRuns
