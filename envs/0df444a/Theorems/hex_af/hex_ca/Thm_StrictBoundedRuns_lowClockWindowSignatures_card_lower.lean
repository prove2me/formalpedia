-- Prove2me | Theorems.hex_af.hex_ca.Thm_StrictBoundedRuns_lowClockWindowSignatures_card_lower
-- name    : StrictBoundedRuns.lowClockWindowSignatures_card_lower
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T17:37:15.480821+00:00
-- url     : https://prove2.me/theorems/afcaade8-57f7-5289-88c8-ce6845ccd797
-- title:
--   Along one orbit with distinct states, low cuts are covered by few clock-window signatures per residue class
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundles `collatzStrictBoundedRunsOrbit` and `collatzStrictBoundedRunsCycle`.
--
--   **Theorem.** Let $w$ be successful from $x$ with pairwise distinct cut states $\mathrm{walk}(w_{<i},x)$, $0\le i\le|w|$. For all $k,H\in\mathbb{N}$, with $C$ the set of cuts $i\le|w|$ whose remaining clock is at least $k$ and whose state is at most $H$, and $S$ the set of clock-$k$ window signatures seen at the cuts in $C$,
--
--   $$\Big\lfloor \frac{|C|}{\lfloor H/(10\cdot 2^k)\rfloor+1}\Big\rfloor\ \le\ |S|$$
--
--   (natural-number division). Two cuts with the same signature have states congruent modulo $10\cdot 2^k$, so each signature accounts for at most $\lfloor H/(10\cdot 2^k)\rfloor+1$ cuts.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8b.lean, sha256 d27bca23f46d17c13e2196d2fbd7aaba157070f7c589289154a7c5ed37cc22a6 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem lowClockWindowSignatures_card_lower.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_4c.hex_0f.Def_collatzStrictBoundedRunsCycle

namespace StrictBoundedRuns

theorem lowClockWindowSignatures_card_lower
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x) :
    (lowClockWindowCuts w x k H).card /
        (H / (10 * 2 ^ k) + 1) ≤
      (lowClockWindowSignatures w x k H).card := by sorry

end StrictBoundedRuns
