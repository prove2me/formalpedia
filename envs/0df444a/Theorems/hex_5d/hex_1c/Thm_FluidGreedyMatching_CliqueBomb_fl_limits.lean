-- Prove2me | Theorems.hex_5d.hex_1c.Thm_FluidGreedyMatching_CliqueBomb_fl_limits
-- name    : FluidGreedyMatching.CliqueBomb.fl_limits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:31.50769+00:00
-- url     : https://prove2.me/theorems/5d1c8960-117c-5e8d-a8d7-db197594a238
-- title:
--   Integrability and limits of the exact Double-Bomb integral
-- statement:
--   Let $f$ be the exact integrand of Eq. (5.4) at $\sigma=1$, $h$ the hub density as a function of $r$, $q=rh$ and $q_*$ the terminal satellite density. Then
--
--   1. $f$ is integrable on $[1,\infty)$;
--   2. $h(r)\to0$ as $r\to\infty$;
--   3. $$\int_1^R f(r)\,dr+q(R)^2\longrightarrow \int_1^\infty f(r)\,dr+q_*^2=3\rho\qquad(R\to\infty).$$
--
--   So the matching mass before hub exhaustion plus the surviving intact satellite pairs converges to $\Lambda_1(1)=3\rho$.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Section 5.3, Eq. (5.4), p. 25, and Theorem 1.4

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_limits :
    IntegrableOn exactIntegrand (Set.Ici (1 : ℝ)) volume ∧
    Tendsto hubAsRatio atTop (𝓝 0) ∧
    Tendsto (fun R => trajR R 7 + trajR R 4) atTop (𝓝 (3 * rho)) := by sorry

end FluidGreedyMatching.CliqueBomb
