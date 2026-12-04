-- Prove2me | Theorems.hex_a2.hex_09.Thm_StrictBoundedRuns_strict_cycle_equation
-- name    : StrictBoundedRuns.strict_cycle_equation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T18:31:06.097944+00:00
-- url     : https://prove2.me/theorems/a2093c93-8127-5eaf-bd2b-5e71c7e4c1e5
-- title:
--   The cycle equation of a strict guarded cycle: $x\,(2^K-3^P)=N_w$ with $3^P<2^K$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), the word clock $\mathrm{clock}(w)=\sum b_a$, and from `collatzStrictBoundedRunsCycle` the ternary exponent $P(w)=\sum t_a$ and the ordered numerator $N_w$ ($N_{[\,]}=0$, $N_{a::w}=3^{P(w)}c_a+2^{b_a}N_w$); the objects of `collatzStrictBoundedRunsBackward` are described in that bundle.
--
--   **Theorem.** Let $w$ be a nonempty word successful from $x$ with $\mathrm{walk}(w,x)=x$, and put $K=\mathrm{clock}(w)$, $P=P(w)$. Then, in the integers,
--
--   $$3^P<2^K\qquad\text{and}\qquad x\,(2^K-3^P)=N_w.$$
--
--   This is the exact fixed-point equation of the affine map of $w$; in particular $2^K-3^P$ divides $N_w$ at every strict cycle.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR9.lean, sha256 816e36bf0301f00454bafd3f4530e8a7e3e91d29464570ed1b2cc77f10067017 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem strict_cycle_equation.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward

namespace StrictBoundedRuns

theorem strict_cycle_equation {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (3 : ℤ) ^ wordTernary w < 2 ^ wordClock w ∧
      (x : ℤ) * ((2 : ℤ) ^ wordClock w - (3 : ℤ) ^ wordTernary w) =
        (wordNumerator w : ℤ) := by sorry

end StrictBoundedRuns
