-- Prove2me | Theorems.hex_64.hex_31.Thm_StrictBoundedRuns_one_orbit_occupation_bound
-- name    : StrictBoundedRuns.one_orbit_occupation_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T16:01:07.706024+00:00
-- url     : https://prove2.me/theorems/6431b483-a772-5e47-bd0f-1750b5505b61
-- title:
--   A single successful orbit with distinct states visits $[0,H]$ at most $2^{101}H^{149/2000}$ times
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundle `collatzStrictBoundedRunsOrbit`.
--
--   **Theorem.** Let $H\ge 1$ be real, and let $w$ be a word successful from $x$ whose cut states $x_i=\mathrm{walk}(w_{<i},x)$, $0\le i\le |w|$, are pairwise distinct. Then
--
--   $$\#\{\,i\le |w| : x_i\le H\,\}\;\le\;2^{101}\,H^{149/2000}.$$
--
--   A single non-repeating guarded orbit therefore spends only a power-saving number of steps below any height $H$, with the same exponent $149/2000$ as the count of escaping starts.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR7.lean, sha256 57f22377b81ecd60c62e5f31791a4ef0272ecd247c4c0495d9bd4adbd35cec78 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem one_orbit_occupation_bound.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d6.hex_44.Def_collatzStrictBoundedRunsOrbit

namespace StrictBoundedRuns

theorem one_orbit_occupation_bound
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitLowCuts H w x).card : ℝ) ≤
      oneOrbitOccupationConstant * H ^ (r17Exponent : ℝ) := by sorry

end StrictBoundedRuns
