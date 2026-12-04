-- Prove2me | Theorems.hex_88.hex_86.Thm_StrictBoundedRuns_bounded_orbit_imp_cycle
-- name    : StrictBoundedRuns.bounded_orbit_imp_cycle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T16:02:00.392376+00:00
-- url     : https://prove2.me/theorems/88863e92-020e-5ba5-8f12-6887666c3b3f
-- title:
--   A bounded infinite guarded orbit forces its start onto a strict cycle
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, and the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds) from `collatzStrictBoundedRuns`, and the objects of the bundle `collatzStrictBoundedRunsOrbit`.
--
--   **Theorem.** Let $e:\mathbb{N}\to\{A,B\}$ be an infinite itinerary from $x$, and suppose the states $\mathrm{walk}([e(0),\dots,e(n-1)],x)$ are bounded by some $N$ for all $n$. Then there is a nonempty word $w$ successful from $x$ with
--
--   $$\mathrm{walk}(w,x)=x.$$
--
--   Thus an infinite guarded orbit that is not a cycle must be unbounded.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR7.lean, sha256 57f22377b81ecd60c62e5f31791a4ef0272ecd247c4c0495d9bd4adbd35cec78 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem bounded_orbit_imp_cycle.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d6.hex_44.Def_collatzStrictBoundedRunsOrbit

namespace StrictBoundedRuns

theorem bounded_orbit_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hbounded : ∃ N : ℕ, ∀ n, itineraryState e x n ≤ N) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by sorry

end StrictBoundedRuns
