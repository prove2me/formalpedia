-- Prove2me | Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
-- name    : BOLDSelect.Balance.pics_rate_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:51:02.474389+00:00
-- url     : https://prove2.me/theorems/9962cdfc-5ae8-5103-aaa4-f846deb552f1
-- title:
--   PICS rate (1), general laws: $-\frac1n\log P(\mathrm{IS}_n)\to\min_{x\ne x^*}\Gamma_x$
-- statement:
--   **The probability of incorrect selection decays at rate $\min_{x\ne x^*}\Gamma_x$ (equation (1) for general sampling distributions).**
--
--   Consider the sampling model of the paper. Observations $W_{x,k}$ are mutually independent, $W_{x,k}$ has law $F_x$, and no $F_x$ is a point mass. System $x^*$ is the one to be selected. Let the static sample counts satisfy $N^n_x/n\to\alpha_x>0$. Suppose that for each $x\ne x^*$ the minimizer $u_x$ of (4) is a common tilted mean,
--   $$\Psi_{x^*}'(l^*_x)=\Psi_x'(l_x)=u_x,\qquad\alpha_{x^*}l^*_x+\alpha_xl_x=0,\qquad l_x\ge0,$$
--   with interior tilts $l^*_x$, $l_x$. These are the first-order conditions (9). Define the pairwise rates
--   $$\Gamma_x=\alpha_{x^*}I_{x^*}(u_x)+\alpha_xI_x(u_x),\qquad I_z(u)=\sup_\gamma\big(\gamma u-\Psi_z(\gamma)\big).$$
--   Then the probability of incorrect selection, $\mathrm{IS}_n=\{\exists x\ne x^*:\ \theta^n_{x^*}\le\theta^n_x\}$, satisfies
--   $$\lim_{n\to\infty}-\frac1n\log P(\mathrm{IS}_n)=\min_{x\ne x^*}\Gamma_x .$$
--
--   This is equation (1) of p. 3369, combined with the pairwise identity (3)–(4) of p. 3370. The exponent of the probability of incorrect selection under a static allocation $\alpha$ is the smallest pairwise exponent, which is the objective $\Gamma(\alpha;\mu)$ of the allocation problem (2).
--
--   **Formalization Note.** The sampling model is `ObsArray P F W`. "Not a point mass" is `∀ c, F x {c}ᶜ ≠ 0`, $\Psi$ is `cgf id`, and $I_z$ is `legendre (logMGF (F z) id)`. The probability is `P.real`, and the minimum is an infimum over the finite type `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369, eq. (1) (rate of the probability of incorrect selection) combined with eqs. (3)-(4) and (9), p. 3370

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_f3.hex_ab.Thm_BOLDSelect_Balance_pics_rate_eq_min_pairwise

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pics_rate_general {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (hnd : ∀ x, ∀ c : ℝ, F x {c}ᶜ ≠ 0)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (lstar l u : Fin M → ℝ)
    (hlstar : ∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (F xstar)))
    (hl : ∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (F x)))
    (hustar : ∀ x, x ≠ xstar → deriv (cgf id (F xstar)) (lstar x) = u x)
    (hu : ∀ x, x ≠ xstar → deriv (cgf id (F x)) (l x) = u x)
    (hbal : ∀ x, x ≠ xstar → α xstar * lstar x + α x * l x = 0)
    (hl0 : ∀ x, x ≠ xstar → 0 ≤ l x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F xstar) id) (u x)).toReal +
        α x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (u x)).toReal))) := by sorry

end BOLDSelect.Balance
