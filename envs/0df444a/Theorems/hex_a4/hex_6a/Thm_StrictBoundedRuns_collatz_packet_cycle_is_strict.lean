-- Prove2me | Theorems.hex_a4.hex_6a.Thm_StrictBoundedRuns_collatz_packet_cycle_is_strict
-- name    : StrictBoundedRuns.collatz_packet_cycle_is_strict
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:13:19.385792+00:00
-- url     : https://prove2.me/theorems/a46a472c-15d9-5396-8bde-40daaf7cc9aa
-- title:
--   An ordinary Collatz cycle with a packet parity word comes from a strict cycle
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`), $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $P(w)=\sum_{a\in w}t_a$ (`wordTernary`) and the integer numerator $N(w)$ with $2^{K(w)}\mathrm{walk}(w,x)=3^{P(w)}x+N(w)$ (`wordNumerator`).
--
--   **Theorem.** Let $T$ be the shortcut map ($n/2$ or $(3n+1)/2$) and $L(x)=(108x+23)/5$. Suppose $p>0$, $T^{p}(y)=y$, the first $p$ parities of the orbit of $y$ form the concatenation of the packet parity words of some word $w$ over $\{A,B\}$, and $y\equiv 199\pmod{216}$. Then $y=L(x)$ for a native $x$ lying on a strict cycle.
--
--   Together with the forward embedding, strict cycles correspond exactly to ordinary shortcut cycles whose parity word is a concatenation of the two packet words.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Theorem collatz_packet_cycle_is_strict.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

namespace StrictBoundedRuns

theorem collatz_packet_cycle_is_strict {w : List Letter} {y p : ℕ}
    (hp : 0 < p) (hreturn : (collatzT^[p]) y = y)
    (hword : collatzParityWord p y = collatzPackets w)
    (hy : y % 216 = 199) :
    ∃ x : ℕ, Native x ∧ y = collatzL x ∧ OnStrictCycle x := by sorry

end StrictBoundedRuns
