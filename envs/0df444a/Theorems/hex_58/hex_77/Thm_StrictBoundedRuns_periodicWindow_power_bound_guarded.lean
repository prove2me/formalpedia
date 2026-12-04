-- Prove2me | Theorems.hex_58.hex_77.Thm_StrictBoundedRuns_periodicWindow_power_bound_guarded
-- name    : StrictBoundedRuns.periodicWindow_power_bound_guarded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:33:03.825036+00:00
-- url     : https://prove2.me/theorems/587706cd-9a5f-582f-b587-18ee50afdaf4
-- title:
--   A powered word forces a large defect with 2^(k K(z)+11)
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word $w$ over $\{A,B\}$ is successful from $x$ (`Successful`) when $x\equiv 9 \pmod{10}$ and every letter is allowed along its walk; `walk w x` is the endpoint. Let $K(w)$ be the binary clock (`wordClock`: $11$ per $A$, $16$ per $B$), $P(w)$ the ternary clock ($7$ per $A$, $10$ per $B$), $N(w)$ the integer numerator of $w$ (`wordNumerator`), and $D(w)=2^{K(w)}-3^{P(w)}$ (`stammeringDenominator`). `aRuns w` is the number of maximal runs of consecutive letters $A$ in $w$, and $w^k$ (`repeatBlock`) is the $k$-fold concatenation.
--
--   **Theorem.** Let $z$ be a nonempty word and $k$ a natural number, and suppose $z^k$ is successful from the natural number $x$ and a further letter $a$ is allowed at the endpoint of $z^k$ (`Guard a (walk (repeatBlock z k) x)`). If $D(z)\,x\neq N(z)$, then
--
--   $$2^{\,k\,K(z)+11}\ \le\ \big|D(z)\,x-N(z)\big|.$$
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR21.lean, sha256 356fa66742dabd9d5f6e8b5334ac899180c05b7d596ad64de39c63cc32d06df2. Original formalization of this contribution; no external source. Theorem periodicWindow_power_bound_guarded.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

namespace StrictBoundedRuns

theorem periodicWindow_power_bound_guarded
    (z : List Letter) (k x : ℕ) (a : Letter) (hz : z ≠ [])
    (hs : Successful (repeatBlock z k) x)
    (hg : Guard a (walk (repeatBlock z k) x))
    (hne : stammeringDenominator z * (x : ℤ) ≠ (wordNumerator z : ℤ)) :
    (2 : ℤ) ^ (k * wordClock z + 11) ≤
      |stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ)| := by sorry

end StrictBoundedRuns
