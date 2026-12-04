-- Prove2me | Theorems.hex_4d.hex_26.Thm_StrictBoundedRuns_Christoffel_phaseClock_mechanical_numerator_cleared
-- name    : StrictBoundedRuns.Christoffel.phaseClock_mechanical_numerator_cleared
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T17:33:17.451522+00:00
-- url     : https://prove2.me/theorems/4d264727-b6eb-5f3c-ae65-d6e2aa9effdd
-- title:
--   Closed form of the Christoffel cycle numerator modulo 2^K - 3^P
-- statement:
--   Use the guarded maps of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$, allowed when $v_2(81x+7)=11$, and $B(x)=(3^{10}x+5103)/2^{16}$, allowed when $v_2(81x+7)=16$ (`Guard`, `step`). A word is successful from $x$ (`Successful`) when every letter is allowed along its walk (`walk`). An $A$-run of length $k$ is the word $A^k$, a $B$-run is $B^k$.
--
--   **Theorem.** Let $u,v$ be coprime naturals, $K=11u+16v$, $P=7u+10v$, $D=2^K-3^P>0$, $a,b$ naturals with $ub=va+1$, and $T=X^aY^b$ the phase unit in $\mathbb Z/D\mathbb Z$ ($X=2^{11}3^{-7}$, $Y=2^{16}3^{-10}$). For the lower Christoffel word $w$ (`mechanicalWord u v`) with numerator $N(w)$ (`wordNumerator`),
--
--   $$3^{7}\,(T-1)\,N(w)\;=\;35\cdot 3^{P}\qquad\text{in } \mathbb Z/D\mathbb Z .$$
--
--   Since $T-1$ is a unit, this determines $N(w)$ modulo $D$ in closed form and gives $\gcd(D,N(w))=\gcd(D,35)$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR17.lean, sha256 9abab655c3ea1ad86dfddfb510a0e5cc1c2fde0d66ee5a6280af15b44c5eb428. Original formalization of this contribution; no external source. Theorem phaseClock_mechanical_numerator_cleared.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem phaseClock_mechanical_numerator_cleared (u v a b : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    (3 : ZMod (phaseClockD u v)) ^ 7 *
      ((phaseClockT (phaseClockD u v) a b - 1) *
        (wordNumerator (mechanicalWord u v) : ZMod (phaseClockD u v))) =
      35 * (3 : ZMod (phaseClockD u v)) ^ (7 * u + 10 * v) := by sorry

end StrictBoundedRuns.Christoffel
