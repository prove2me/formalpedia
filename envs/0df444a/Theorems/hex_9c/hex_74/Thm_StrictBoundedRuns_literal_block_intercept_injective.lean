-- Prove2me | Theorems.hex_9c.hex_74.Thm_StrictBoundedRuns_literal_block_intercept_injective
-- name    : StrictBoundedRuns.literal_block_intercept_injective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T21:54:13.479258+00:00
-- url     : https://prove2.me/theorems/9c74beb5-82ad-5aec-81c4-e99f4dca5fcd
-- title:
--   A word is determined by its clock, ternary clock and numerator
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and "$w$ is successful from $x$" from `collatzStrictBoundedRuns`; for a word $w$ let $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $V(w)=\sum_{a\in w}t_a$ (`wordTernary`) and $N(a{:}w)=3^{V(w)}c_a+2^{b_a}N(w)$, $N([])=0$ (`wordNumerator`), so that $2^{K(w)}\,\mathrm{walk}(w,y)=3^{V(w)}y+N(w)$ whenever $w$ is successful from $y$.
--
--   **Theorem.** If $u,v$ are words over $\{A,B\}$ with $K(u)=K(v)$, $V(u)=V(v)$ and $N(u)=N(v)$, then $u=v$.
--
--   So the affine intercept (together with the two clocks) separates distinct literal blocks. The proof compares the two numerators at the first differing letter: the difference of intercepts has an exact $2$-adic valuation at that position, so it cannot vanish.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR11.lean, sha256 745375b2144baaa62710f7efb11a0704fc368e08a9379325699e1bde9de8d854. Original formalization of this contribution; no external source. Theorem StrictBoundedRuns.literal_block_intercept_injective.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary

namespace StrictBoundedRuns

theorem literal_block_intercept_injective (u v : List Letter)
    (hk : wordClock u = wordClock v)
    (hp : wordTernary u = wordTernary v)
    (hn : ((wordNumerator u : ℕ) : ℤ) =
      ((wordNumerator v : ℕ) : ℤ)) : u = v := by sorry

end StrictBoundedRuns
