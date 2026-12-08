-- Prove2me | Theorems.hex_a4.hex_7c.Thm_BOLDSelect_Balance_poisson_pics_rate
-- name    : BOLDSelect.Balance.poisson_pics_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:04:55.622897+00:00
-- url     : https://prove2.me/theorems/a47c35b0-2626-56b0-9276-ec3e57b7f139
-- title:
--   Poisson PICS rate (1): $-\frac1n\log P(\mathrm{IS}_n)\to\min_x[\alpha_{x^*}\Lambda^*_{\lambda_{x^*}}(u_x)+\alpha_x\Lambda^*_{\lambda_x}(u_x)]$
-- statement:
--   **Rate of the probability of incorrect selection for Poisson systems (equation (1) for Poisson outputs).**
--
--   Consider $M$ Poisson systems. The observations $W_{x,k}\sim\mathrm{Poisson}(\lambda_x)$ are mutually independent, every $\lambda_x>0$, and system $x^*$ has the largest mean: $\lambda_x\le\lambda_{x^*}$ for all $x$. Let the static sample counts satisfy $N^n_x/n\to\alpha_x>0$. For each $x\ne x^*$, let $u_x>0$ be the weighted geometric mean
--   $$(\alpha_{x^*}+\alpha_x)\log u_x=\alpha_{x^*}\log\lambda_{x^*}+\alpha_x\log\lambda_x .$$
--   Let $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}\le\theta^n_x\}$ be the event of incorrect selection, where $\theta^n_x$ is the sample mean of the first $N^n_x$ observations of system $x$. Then
--   $$-\frac1n\log P(\mathrm{IS}_n)\ \longrightarrow\ \min_{x\ne x^*}\Big[\alpha_{x^*}\Lambda^*_{\lambda_{x^*}}(u_x)+\alpha_x\Lambda^*_{\lambda_x}(u_x)\Big],$$
--   where $\Lambda^*_\lambda(u)=u\log\frac u\lambda-u+\lambda$ is the Cramér rate function of the Poisson$(\lambda)$ law.
--
--   This is equation (1) on p. 3369, specialized to Poisson outputs. The exponent is the objective $\Gamma(\alpha;\mu)$ of the allocation problem (2). Each pairwise rate $\Gamma_x$ is given by (4), evaluated at its minimizer $u_x$, which is characterized by the balance condition in (3). Poisson outputs are among the distributional families the paper treats on p. 3372.
--
--   **Formalization Note.** The Poisson$(\lambda)$ law on $\mathbb R$ is the pushforward of Mathlib's `poissonMeasure` along $\mathbb N\to\mathbb R$. The probability is `P.real`, and the minimum is written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369, eq. (1) (rate of the probability of incorrect selection) combined with eqs. (3)-(4) and (9), p. 3370, instantiated for Poisson outputs (p. 3372)

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem poisson_pics_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hF : ∀ x, F x = (poissonMeasure (lam x).toNNReal).map (Nat.cast : ℕ → ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → lam x ≤ lam xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x)
    (hroot : ∀ x, x ≠ xstar → (α xstar + α x) * Real.log (u x) =
      α xstar * Real.log (lam xstar) + α x * Real.log (lam x)) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (u x * Real.log (u x / lam xstar) - u x + lam xstar) +
          α x * (u x * Real.log (u x / lam x) - u x + lam x)))) := by sorry

end BOLDSelect.Balance
