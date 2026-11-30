-- Prove2me | Theorems.hex_b8.hex_46.Thm_FluidGreedyMatching_CliqueBomb_fl_drift_approx
-- name    : FluidGreedyMatching.CliqueBomb.fl_drift_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:46.025876+00:00
-- url     : https://prove2.me/theorems/b846c0c2-146a-4428-a354-892ef4c8df0b
-- title:
--   The exact Double-Bomb drift is within O(1/N) of the limiting drift
-- statement:
--   Fix $\kappa\in\{0,1\}$ and $e>0$. There is a constant $C\ge0$ such that for every scale $N>0$ and every counter vector $c\in\mathbb R^8$ whose rescaling $z=c/N$ lies in the box
--   $$\{z:\ 0\le z_i\le 3\ (i=1,\dots,8),\ z_1\ge e,\ z_2\ge e\},$$
--   each coordinate of the exact one-step drift of the counters differs from the limiting step-time drift $F(z)=g(z)/u(z)$ of Eq. (5.2) by at most $C/N$:
--   $$\big|\mathbb E[\Delta c_i]-F_i(c/N)\big|\le \frac{C}{N}.$$
--   Here $g$ are the log-time rates of Eq. (5.2) and $u$ is the active mass.
--
--   This is the drift estimate of condition (C2): replacing $d_X$ by $N\eta_X$, $H_X/(H_X+1)$ by $1$ and dropping the antenna and partner options changes each transition probability by $O(1/N)$ while the hubs have positive density.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C2), pp. 23-24

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_drift_approx (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (c : Vec 8), 0 < N → inBox e (N⁻¹ • c) →
      ∀ i, |exactDrift κ c i - limDrift κ (N⁻¹ • c) i| ≤ C / N := by sorry

end FluidGreedyMatching.CliqueBomb
