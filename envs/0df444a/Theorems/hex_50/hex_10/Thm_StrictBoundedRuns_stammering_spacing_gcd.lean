-- Prove2me | Theorems.hex_50.hex_10.Thm_StrictBoundedRuns_stammering_spacing_gcd
-- name    : StrictBoundedRuns.stammering_spacing_gcd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:13:23.027788+00:00
-- url     : https://prove2.me/theorems/50101af7-c429-5d13-b724-30a3b6dde003
-- title:
--   Stammering: a repeated block either closes or forces a large spacing
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`), $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $P(w)=\sum_{a\in w}t_a$ (`wordTernary`) and the integer numerator $N(w)$ with $2^{K(w)}\mathrm{walk}(w,x)=3^{P(w)}x+N(w)$ (`wordNumerator`).
--
--   **Theorem.** Let $U\,V\,T$ be successful from $y$, where $T$ is a prefix of $V^r$ for some $r$, and suppose one further guard holds after $T$ from both $x_i=\mathrm{walk}(U,y)$ and $x_j=\mathrm{walk}(UV,y)$. Put $D_V=2^{K(V)}-3^{P(V)}$ and $g=\gcd(D_V,N(V))$. Then either $D_V\,x_i=N(V)$ (the orbit closes the block $V$), or
--
--   $$2^{K(T)+11}\cdot\mathrm{lcm}(5,g)\ \Big|\ x_j-x_i .$$
--
--   So a block that repeats on an orbit without closing forces the two occurrences to be congruent modulo a large power of two, which bounds how long an orbit can stammer.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Theorem stammering_spacing_gcd.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

namespace StrictBoundedRuns

theorem stammering_spacing_gcd
    {U V T : List Letter} {y r : ℕ} {a b : Letter}
    (hy : Successful (U ++ V ++ T) y)
    (hT : List.IsPrefix T (List.flatten (List.replicate r V)))
    (hxiGuard : Guard a (walk T (walk U y)))
    (hxjGuard : Guard b (walk T (walk (U ++ V) y))) :
    stammeringDenominator V * (walk U y : ℤ) =
        (wordNumerator V : ℤ) ∨
      (2 : ℤ) ^ (wordClock T + 11) *
          ((Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣
        (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by sorry

end StrictBoundedRuns
