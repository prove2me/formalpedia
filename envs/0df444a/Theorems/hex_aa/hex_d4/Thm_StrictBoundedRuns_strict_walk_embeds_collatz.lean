-- Prove2me | Theorems.hex_aa.hex_d4.Thm_StrictBoundedRuns_strict_walk_embeds_collatz
-- name    : StrictBoundedRuns.strict_walk_embeds_collatz
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:44.020556+00:00
-- url     : https://prove2.me/theorems/aad4224b-eaef-5846-a74a-864aea840678
-- title:
--   A successful strict walk is an ordinary Collatz orbit segment
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $T(n)=n/2$ for $n$ even, $(3n+1)/2$ for $n$ odd, and $L(x)=(108x+23)/5$. If $w$ is successful from $x$, then
--
--   $$T^{K(w)}\big(L(x)\big)\ =\ L\big(\mathrm{walk}(w,x)\big).$$
--
--   So each strict row of clock $b_a$ is exactly $b_a$ ordinary shortcut steps in the coordinate $L$. No closing condition on the walk is needed.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem strict_walk_embeds_collatz.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem strict_walk_embeds_collatz {w : List Letter} {x : ℕ}
    (h : Successful w x) :
    (collatzT^[wordClock w]) (collatzL x) = collatzL (walk w x) := by sorry

end StrictBoundedRuns
