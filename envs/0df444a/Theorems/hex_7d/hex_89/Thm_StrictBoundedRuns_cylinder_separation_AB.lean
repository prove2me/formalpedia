-- Prove2me | Theorems.hex_7d.hex_89.Thm_StrictBoundedRuns_cylinder_separation_AB
-- name    : StrictBoundedRuns.cylinder_separation_AB
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:41.059618+00:00
-- url     : https://prove2.me/theorems/7d8936ec-f9b9-5b7c-97b2-cf5083b9d524
-- title:
--   Children $uA$ and $uB$ lie in different classes modulo $2^{K(u)+12}$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** If $uA$ is successful from $y$ and $uB$ is successful from $y'$, then $y\not\equiv y'\pmod{2^{K(u)+12}}$.
--
--   So the two child cylinders of a word are separated already modulo $2^{K(u)+12}$ (they are single residue classes modulo $10\cdot2^{K(u)+11}$ and $10\cdot 2^{K(u)+16}$).
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem cylinder_separation_AB.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem cylinder_separation_AB
    {u : List Letter} {y y' : ℕ}
    (hyA : Successful (u ++ [Letter.A]) y)
    (hyB : Successful (u ++ [Letter.B]) y') :
    ¬ Nat.ModEq (2 ^ (wordClock u + 12)) y y' := by sorry

end StrictBoundedRuns
