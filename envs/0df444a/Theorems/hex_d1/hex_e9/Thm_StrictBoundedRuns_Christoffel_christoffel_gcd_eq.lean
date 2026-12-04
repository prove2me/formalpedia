-- Prove2me | Theorems.hex_d1.hex_e9.Thm_StrictBoundedRuns_Christoffel_christoffel_gcd_eq
-- name    : StrictBoundedRuns.Christoffel.christoffel_gcd_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T16:08:27.495004+00:00
-- url     : https://prove2.me/theorems/d1e9cd6a-3670-5dac-a243-0b80b1698779
-- title:
--   Christoffel words: the cycle numerator shares exactly gcd(D,35) with D
-- statement:
--   Use the guarded maps $A,B$ of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$ and $B(x)=(3^{10}x+5103)/2^{16}$. A word $w$ over $\{A,B\}$ has binary clock $K(w)=\sum b_a$ (`wordClock`, $b_A=11$, $b_B=16$), ternary clock $P(w)=\sum t_a$ (`wordTernary`, $t_A=7$, $t_B=10$) and integer numerator $N(w)$ (`wordNumerator`) with $2^{K(w)}\,w(x)=3^{P(w)}x+N(w)$; `cycleDenominator w` $=2^{K(w)}-3^{P(w)}$. A strict cycle with word $w$ is a positive integer $x$ with $(2^{K}-3^{P})x=N(w)$. For coprime $u,v$, `mechanicalWord u v` is the lower Christoffel word with $u$ letters $A$ and $v$ letters $B$.
--
--   **Theorem.** Let $u,v$ be coprime naturals, $K=11u+16v$, $P=7u+10v$, $D=2^K-3^P$, and suppose $3^P<2^K$. For the Christoffel word $w$ with these counts,
--
--   $$\gcd\big(D,\ N(w)\big)=\gcd(D,35).$$
--
--   This sharpens divisibility of the gcd by 35 to an equality. Since a strict cycle with word $w$ requires $D\mid N(w)$, no Christoffel word with $D>35$ is the word of a strict cycle.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Theorem christoffel_gcd_eq.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem christoffel_gcd_eq (u v : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v))
      (wordNumerator (mechanicalWord u v)) =
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) 35 := by sorry

end StrictBoundedRuns.Christoffel
