-- Prove2me | Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
-- name    : BOLDSelect.Balance.gamma_pics_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:08:52.591133+00:00
-- url     : https://prove2.me/theorems/a4d4a1e6-574b-5fd1-bec4-3d410bc5bd64
-- title:
--   Gamma PICS rate (1): $-\frac1n\log P(\mathrm{IS}_n)\to\min_x[\alpha_{x^*}I_{x^*}(u_x)+\alpha_xI_x(u_x)]$
-- statement:
--   **Rate of the probability of incorrect selection for gamma systems (equation (1) for gamma outputs).**
--
--   Consider $M$ gamma systems. The observations $W_{x,k}$ are mutually independent, and $W_{x,k}$ is gamma distributed with shape $k_x>0$ and mean $\theta_x>0$ (rate $k_x/\theta_x$). System $x^*$ has the largest mean: $\theta_x\le\theta_{x^*}$ for all $x$. Let the static sample counts satisfy $N^n_x/n\to\alpha_x>0$. For each $x\ne x^*$, let $u_x>0$ be the weighted harmonic mean
--   $$\frac{\alpha_{x^*}k_{x^*}+\alpha_xk_x}{u_x}=\frac{\alpha_{x^*}k_{x^*}}{\theta_{x^*}}+\frac{\alpha_xk_x}{\theta_x}.$$
--   Let $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}\le\theta^n_x\}$ be the event of incorrect selection, where $\theta^n_x$ is the sample mean of the first $N^n_x$ observations of system $x$. Then
--   $$-\frac1n\log P(\mathrm{IS}_n)\ \longrightarrow\ \min_{x\ne x^*}\Big[\alpha_{x^*}I_{x^*}(u_x)+\alpha_xI_x(u_x)\Big],\qquad I_x(u)=k_x\Big(\frac u{\theta_x}-1-\log\frac u{\theta_x}\Big),$$
--   where $I_x$ is the Cramér rate function of the gamma law of system $x$.
--
--   This is equation (1) on p. 3369, specialized to gamma outputs. Exponential outputs are the case $k_x=1$. The exponent is the objective $\Gamma(\alpha;\mu)$ of the allocation problem (2). Each pairwise rate $\Gamma_x$ is given by (4), evaluated at its minimizer $u_x$, which is characterized by the balance condition in (3). Gamma and exponential outputs are among the distributional families the paper treats on p. 3372.
--
--   **Formalization Note.** The gamma law with shape $k$ and rate $k/\theta$ is Mathlib's `gammaMeasure k (k / θ)`. The probability is `P.real`, and the minimum is written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369, eq. (1) (rate of the probability of incorrect selection) combined with eqs. (3)-(4) and (9), p. 3370, instantiated for gamma (including exponential) outputs (p. 3372)

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_pics_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (k θ : Fin M → ℝ) (hk : ∀ x, 0 < k x) (hθ : ∀ x, 0 < θ x)
    (hF : ∀ x, F x = gammaMeasure (k x) (k x / θ x))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → θ x ≤ θ xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x)
    (hroot : ∀ x, x ≠ xstar → (α xstar * k xstar + α x * k x) / u x =
      α xstar * k xstar / θ xstar + α x * k x / θ x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (k xstar * (u x / θ xstar - 1 - Real.log (u x / θ xstar))) +
          α x * (k x * (u x / θ x - 1 - Real.log (u x / θ x)))))) := by sorry

end BOLDSelect.Balance
