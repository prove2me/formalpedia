-- Prove2me | Theorems.hex_65.hex_6b.Thm_StrictBoundedRuns_infinite_itinerary_unique
-- name    : StrictBoundedRuns.infinite_itinerary_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:49.402756+00:00
-- url     : https://prove2.me/theorems/656bf68e-8294-52f1-8851-9c67678e3103
-- title:
--   A strict infinite word is realized by at most one integer
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $e:\mathbb N\to\{A,B\}$ and suppose that for both $x$ and $y$ every prefix $e_0\dots e_{n-1}$ is successful (`InfiniteItinerary`). Then $x=y$.
--
--   No periodicity or escape hypothesis is needed: the cylinders nest with moduli $10\cdot 2^{K}\to\infty$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem infinite_itinerary_unique.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem infinite_itinerary_unique
    {x y : ℕ} {e : ℕ → Letter}
    (hx : InfiniteItinerary x e) (hy : InfiniteItinerary y e) :
    x = y := by sorry

end StrictBoundedRuns
