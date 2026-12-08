-- Prove2me | Theorems.hex_cc.hex_e0.Thm_BOLDSelect_Balance_poisson_rate_quadratic_comparison
-- name    : BOLDSelect.Balance.poisson_rate_quadratic_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:33:30.703485+00:00
-- url     : https://prove2.me/theorems/cce0c33f-e5cb-5cc8-b1dc-6f9fab5985b4
-- title:
--   Poisson rates at the balancing point: $\psi(U;\theta_s)\le 4(\theta_s/\theta_x)^2(k/a)^2\,\psi(U;\theta_x)$
-- statement:
--   A quadratic comparison between the two Poisson rate functions evaluated at their balancing point.
--
--   Let $\psi(v;\theta)=v\log(v/\theta)-v+\theta$ be the Poisson rate function. Let $0<\theta_x<\theta_s$, $a>0$ and $k\ge0$, and let
--
--   $$
--   U=\exp\!\Big(\frac{a\log\theta_s+k\log\theta_x}{a+k}\Big)
--   $$
--
--   be the weighted geometric mean, which solves the balance equation (10) $a\,\partial_u\psi(U;\theta_s)+k\,\partial_u\psi(U;\theta_x)=0$. Then
--
--   $$
--   \psi(U;\theta_s)\ \le\ 4\Big(\frac{\theta_s}{\theta_x}\Big)^2\Big(\frac{k}{a}\Big)^2\,\psi(U;\theta_x).
--   $$
--
--   So when one alternative's sample size $a$ dominates the other's, $k$, the corresponding term $\psi(U;\theta_s)/\psi(U;\theta_x)$ of the balance sum (12) is $O\big((k/a)^2\big)$. This quantitative bound is what makes (12) fail at an alternative sampled far more often than all others.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, root equation (10) and balance condition (12), p. 3372; Poisson rate function

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace BOLDSelect.Balance

theorem poisson_rate_quadratic_comparison (a k θs θx : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 < θx) (hxs : θx < θs) (U : ℝ)
    (hU : U = Real.exp ((a * Real.log θs + k * Real.log θx) / (a + k))) :
    U * Real.log (U / θs) - U + θs ≤
      4 * (θs / θx) ^ 2 * (k / a) ^ 2 * (U * Real.log (U / θx) - U + θx) := by sorry

end BOLDSelect.Balance
