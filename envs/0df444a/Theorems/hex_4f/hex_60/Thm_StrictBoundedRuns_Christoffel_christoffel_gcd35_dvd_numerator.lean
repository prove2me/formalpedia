-- Prove2me | Theorems.hex_4f.hex_60.Thm_StrictBoundedRuns_Christoffel_christoffel_gcd35_dvd_numerator
-- name    : StrictBoundedRuns.Christoffel.christoffel_gcd35_dvd_numerator
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T16:08:30.690825+00:00
-- url     : https://prove2.me/theorems/4f60fb0d-09c7-5d91-bf0b-56334b0b128d
-- title:
--   For every word, gcd(D,35) divides the cycle numerator
-- statement:
--   Use the guarded maps $A,B$ of the strict Collatz subsystem: $A(x)=(3^7x+189)/2^{11}$ and $B(x)=(3^{10}x+5103)/2^{16}$. A word $w$ over $\{A,B\}$ has binary clock $K(w)=\sum b_a$ (`wordClock`, $b_A=11$, $b_B=16$), ternary clock $P(w)=\sum t_a$ (`wordTernary`, $t_A=7$, $t_B=10$) and integer numerator $N(w)$ (`wordNumerator`) with $2^{K(w)}\,w(x)=3^{P(w)}x+N(w)$; `cycleDenominator w` $=2^{K(w)}-3^{P(w)}$. A strict cycle with word $w$ is a positive integer $x$ with $(2^{K}-3^{P})x=N(w)$. For coprime $u,v$, `mechanicalWord u v` is the lower Christoffel word with $u$ letters $A$ and $v$ letters $B$.
--
--   **Theorem.** For every word $w$ with $3^{P(w)}\le 2^{K(w)}$,
--
--   $$\gcd\big(2^{K(w)}-3^{P(w)},\,35\big)\ \Big|\ N(w).$$
--
--   Modulo $35$ every numerator is congruent to $14\,(2^{K}-3^{P})$, so the factors $5$ and $7$ of a cycle denominator never obstruct a cycle.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Theorem christoffel_gcd35_dvd_numerator.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase

namespace StrictBoundedRuns.Christoffel

theorem christoffel_gcd35_dvd_numerator (w : List Letter)
    (hle : (3 : ℕ) ^ wordTernary w ≤ 2 ^ wordClock w) :
    Nat.gcd (cycleDenominator w) 35 ∣ wordNumerator w := by sorry

end StrictBoundedRuns.Christoffel
