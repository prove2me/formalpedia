-- Prove2me | Theorems.hex_4e.hex_39.Thm_FluidGreedyMatching_CliqueBomb_fl_trajR_props
-- name    : FluidGreedyMatching.CliqueBomb.fl_trajR_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:33.362417+00:00
-- url     : https://prove2.me/theorems/4e39365c-2a9c-4797-917d-7405f0522733
-- title:
--   The explicit fluid trajectory of the clique Double-Bomb solves the counter ODE
-- statement:
--   Let $\gamma(r)=r^2+3r+3$ and let $h(r)=r^{-2}\sqrt{\gamma(r)/7}\,e^{(\theta(r)-\theta(1))/\sqrt3}$, $\theta(r)=\arctan\frac{2r+3}{\sqrt3}$, be the hub density as a function of $r=q/h\ge1$. Put $q=rh$, $w=(\gamma(r)/(7r^2))^{1/3}$ and
--   $$Z(r)=\Big(h,h,w,w,q^2,q-q^2,q-q^2,\int_1^r f\Big),$$
--   where $f$ is the exact integrand of Eq. (5.4). Then:
--
--   1. $Z$ solves the counter ODE in the variable $r$: for $r\ge1$,
--   $$Z'(r)=u(Z(r))\,\frac{r+2}{r\gamma(r)}\,F(Z(r)),$$
--   where $F=g/u$ is the limiting step-time drift (so $Z$ solves $dZ/ds=g(Z)$ in log-time $s$ with $ds/dr=(r+2)/(r\gamma(r))$);
--   2. $Z(1)=(1,1,1,1,1,0,0,0)$;
--   3. $0\le Z_i(r)\le 2$ for all coordinates;
--   4. $h$ is nonincreasing and positive on $[1,\infty)$;
--   5. the step time $\int_1^R u(Z(x))\frac{x+2}{x\gamma(x)}\,dx$ is at most $6$.
--
--   This identifies the symmetric solution of Eq. (5.2) with $\sigma=\kappa=1$ in closed form.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C3), p. 24, and Section 5.3 (Eq. 5.4), p. 25

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_trajR_props :
    (∀ r : ℝ, 1 ≤ r → HasDerivAt trajR
      ((activeMass (trajR r) * ((r + 2) / (r * gamma r))) • limDrift true (trajR r)) r) ∧
    trajR 1 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧
    (∀ r : ℝ, 1 ≤ r → ∀ i, 0 ≤ trajR r i ∧ trajR r i ≤ 2) ∧
    AntitoneOn hubAsRatio (Set.Ici 1) ∧ (∀ r : ℝ, 1 ≤ r → 0 < hubAsRatio r) ∧
    (∀ R : ℝ, 1 ≤ R →
      ∫ x in (1 : ℝ)..R, activeMass (trajR x) * ((x + 2) / (x * gamma x)) ≤ 6) := by sorry

end FluidGreedyMatching.CliqueBomb
