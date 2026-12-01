-- Prove2me | Theorems.hex_9e.hex_4d.Thm_BOLDSelect_Balance_gamma_closed_form_balance_optimal
-- name    : BOLDSelect.Balance.gamma_closed_form_balance_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:13:21.146096+00:00
-- url     : https://prove2.me/theorems/9e4d452a-2946-5f1e-8731-b7d6be32286f
-- title:
--   Gamma families: closed-form balance conditions (5)–(6) imply optimality
-- statement:
--   For gamma sampling distributions, the balance conditions (5)–(6), written in closed form, imply optimality for problem (2).
--
--   Let the alternatives have gamma sampling distributions with known shapes $k_x>0$ and means $\mu_x>0$; the rate function is $I_x(v;\theta)=k_x\varphi(v/\theta)$ with $\varphi(s)=s-1-\log s$. Let $x^*$ be the unique best alternative. For a positive allocation $q$ with $\sum_xq_x=1$, let
--
--   $$
--   U_x=\frac{q_{x^*}k_{x^*}+q_xk_x}{q_{x^*}k_{x^*}/\mu_{x^*}+q_xk_x/\mu_x}
--   $$
--
--   be the weighted harmonic mean of $\mu_{x^*}$ and $\mu_x$; it is the minimiser in the pairwise rate (4). Suppose $q$ satisfies:
--
--   1. the total balance condition (5),
--   $$\sum_{x\ne x^*}\frac{k_{x^*}\varphi(U_x/\mu_{x^*})}{k_x\varphi(U_x/\mu_x)}=1;$$
--   2. the individual balance condition (6): the closed-form pairwise rates
--   $$\Gamma_x(q)=q_{x^*}k_{x^*}\log\frac{\mu_{x^*}}{U_x}+q_xk_x\log\frac{\mu_x}{U_x}$$
--   coincide for all $x\ne x^*$.
--
--   Then $q$ is optimal for problem (2): for every nonnegative allocation $\beta$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(q)$, where both sides are the infima (4) over $[\mu_\cdot,\mu_{x^*}]$.
--
--   This makes the optimality conditions (5)–(6) of the source (pp. 3370–3371) explicit for gamma families, including exponential ones ($k_x=1$). These are the closed-form quantities that BOLD's statistics (12)–(13) converge to (Theorems 3–4).
--
--   **Formalization Note** The conclusion is in the same $[0,\infty]$-valued form as `balance_conditions_optimal`, of which this is an instance.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6), pp. 3370-3371; (12)-(13), p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gamma_closed_form_balance_optimal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (U : Fin M → ℝ) (hU : ∀ x, U x = (q xstar * k xstar + q x * k x) /
      (q xstar * k xstar / μ xstar + q x * k x / μ x))
    (h5 : ∑ x ∈ univ.erase xstar, k xstar * (U x / μ xstar - 1 - Real.log (U x / μ xstar)) /
      (k x * (U x / μ x - 1 - Real.log (U x / μ x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * k xstar * Real.log (μ xstar / U y) + q y * k y * Real.log (μ y / U y) =
      q xstar * k xstar * Real.log (μ xstar / U z) + q z * k z * Real.log (μ z / U z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 ≤ β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (q x) * rateE Fam x v (μ x)) := by sorry

end BOLDSelect.Balance
