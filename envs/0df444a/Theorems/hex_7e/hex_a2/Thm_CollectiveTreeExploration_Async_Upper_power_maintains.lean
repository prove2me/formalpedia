-- Prove2me | Theorems.hex_7e.hex_a2.Thm_CollectiveTreeExploration_Async_Upper_power_maintains
-- name    : CollectiveTreeExploration.Async.Upper.power_maintains
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:09.861136+00:00
-- url     : https://prove2.me/theorems/7ea260a7-d96f-45d2-bbd5-0b1afc1390ce
-- title:
--   The power strategy maintains cost $\frac{8192}{\log(4/3)}k\log^2(2k)D$
-- statement:
--   Let $k\ge 2$ and let $S_k$ be the tree-mining strategy of Section 3.1, which tracks the minimizer of the multiscale power regularizer $\Phi_T(y)=\sum_{u\ne r} d_u\,y_u^{1+\varepsilon}$ with $\varepsilon=\log(4/3)/\log(2k)$. Then $S_k$ is well formed (all its responses are legal and its elongation trajectories are measurable integral configurations), and along every play of the continuous tree-mining game in which the tree has depth at most $D$ at all times, its cumulative cost is at most
--   $$\frac{8192}{\log(4/3)}\,k\,\log^2(2k)\,D .$$
--
--   This is Theorem 2.2 of the source, stated for the explicit strategy $S_k$ instead of an existential strategy, so that further properties of $S_k$ (such as the regularity of its elongation plans) can be used together with the cost bound.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, Theorem 2.2 (p.6), proved from Propositions 3.2 and 3.3 (p.7).

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.Upper

theorem power_maintains (k : ℕ) (hk : 2 ≤ k) :
    MaintainsCost (powerStrategy k)
      (fun D => 8192 / Real.log (4 / 3) * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * D) := by sorry

end CollectiveTreeExploration.Async.Upper
