-- Prove2me | Theorems.hex_5e.hex_35.Thm_StrictBoundedRuns_strictBinaryFinitePath_charging
-- name    : StrictBoundedRuns.strictBinaryFinitePath_charging
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T21:54:02.141429+00:00
-- url     : https://prove2.me/theorems/5e35c0b3-4991-5632-b544-aa0be7e32504
-- title:
--   Binary digit weight charges the clean runs along a finite strict path
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$) from `collatzStrictBoundedRuns` and the binary split quantities of `collatzStrictBoundedRunsBinary`.
--
--   **Theorem.** Let $x_0,\dots,x_t$ be a finite strict path with letters $a_0,\dots,a_{t-1}$ (`binaryStrictPath`: every guard holds and $x_{i+1}=\mathrm{step}(a_i,x_i)$). Let $R\ge 0$ and let $H_r(i)$ be splits with $2^{H_r(i)+r}\le x_i<2^{H_r(i)+r+1}$ (`binaryTopSplit r`) and $H_r(i)\ge 16$ for all $r<R$ and $i\le t$. Then
--
--   $$\sum_{r<R}\Big\lfloor \frac{t}{\lfloor r/11\rfloor+1}\Big\rfloor\ \le\ 32\sum_{i=0}^{t} s_2(x_i),$$
--
--   where $s_2$ is the binary digit sum. Mechanism: at scale $r$, a row whose two zero windows (sixteen bits below each split) are both clean forces the homogeneous identity between the upper limbs, a clean run has length at most $\lfloor r/11\rfloor$, so each scale has at least $\lfloor t/(\lfloor r/11\rfloor+1)\rfloor$ dirty rows; each dirty row meets a nonzero bit, and each nonzero bit of $x_i$ meets at most sixteen windows at that cut, each row touching two cuts.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR11.lean, sha256 745375b2144baaa62710f7efb11a0704fc368e08a9379325699e1bde9de8d854. Original formalization of this contribution; no external source. Theorem StrictBoundedRuns.strictBinaryFinitePath_charging.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary

namespace StrictBoundedRuns

theorem strictBinaryFinitePath_charging
    (t R : ℕ) (x : ℕ → ℕ) (a : ℕ → Letter) (H : ℕ → ℕ → ℕ)
    (hp : binaryStrictPath t x a)
    (ht : ∀ r < R, ∀ i ≤ t, binaryTopSplit r (H r i) (x i))
    (hh : ∀ r < R, ∀ i ≤ t, 16 ≤ H r i) :
    (∑ r ∈ Finset.range R, t / (binaryCleanRunCap r + 1)) ≤
      32 * ∑ i ∈ Finset.range (t + 1), binaryDigitWeight (x i) := by sorry

end StrictBoundedRuns
