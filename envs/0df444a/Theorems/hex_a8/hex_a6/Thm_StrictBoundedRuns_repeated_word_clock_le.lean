-- Prove2me | Theorems.hex_a8.hex_a6.Thm_StrictBoundedRuns_repeated_word_clock_le
-- name    : StrictBoundedRuns.repeated_word_clock_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T18:31:19.990625+00:00
-- url     : https://prove2.me/theorems/a8a649bd-0fc3-5671-860d-c6dd703ae8e1
-- title:
--   Two distinct states below $H$ that start the same successful word force $10\cdot 2^{\mathrm{clock}(u)}\le H$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), the word clock $\mathrm{clock}(w)=\sum b_a$, and from `collatzStrictBoundedRunsCycle` the ternary exponent $P(w)=\sum t_a$ and the ordered numerator $N_w$ ($N_{[\,]}=0$, $N_{a::w}=3^{P(w)}c_a+2^{b_a}N_w$); the objects of `collatzStrictBoundedRunsBackward` are described in that bundle.
--
--   **Theorem.** Let $u$ be successful from both $y$ and $y'$, with $y\ne y'$ and $y,y'\le H$. Then
--
--   $$10\cdot 2^{\mathrm{clock}(u)}\ \le\ H.$$
--
--   Starts of a successful word $u$ form one residue class modulo $10\cdot 2^{\mathrm{clock}(u)}$, so a word can repeat below height $H$ only if its clock is at most $\log_2(H/10)$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR9.lean, sha256 816e36bf0301f00454bafd3f4530e8a7e3e91d29464570ed1b2cc77f10067017 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem repeated_word_clock_le.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward

namespace StrictBoundedRuns

theorem repeated_word_clock_le
    {y y' H : ℕ} {u : List Letter}
    (hy : Successful u y) (hy' : Successful u y')
    (hne : y ≠ y') (hH : y ≤ H) (hH' : y' ≤ H) :
    10 * 2 ^ wordClock u ≤ H := by sorry

end StrictBoundedRuns
