-- Prove2me | Theorems.hex_60.hex_46.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_bernoulli
-- name    : BOLDSelect.Balance.bold_total_balance_of_consistent_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:55:36.398487+00:00
-- url     : https://prove2.me/theorems/604675c2-6c35-5145-8f00-c6fca05a77a7
-- title:
--   Bernoulli BOLD, Theorem 3 along a consistent run: the balance sum tends to 1
-- statement:
--   Theorem 3 of the paper for Bernoulli outputs, along a single consistent run: the BOLD balance sum converges to $1$.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$, and with distinct true means $0<\mu_x<1$. Assume $x^*$ has the strictly largest true mean. Along the given path, the observations $W^k_x$ satisfy the strong law $\frac1k\sum_{j<k}W^j_x\to\mu_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on this path, started from an arbitrary initial vector $\theta^0$. Suppose the run is consistent, that is, $N^n_x\to\infty$ for every $x$. Then the balance sum of the total balance condition (5), evaluated at the sample sizes $N^n$ and the sample means $\theta^n$, satisfies
--
--   $$
--   \sum_{y\neq x^*}\frac{I\big(\bar u^n_{x^*,y};\theta^n_{x^*}\big)}{I\big(\bar u^n_{x^*,y};\theta^n_y\big)}\;\longrightarrow\;1\qquad(n\to\infty),
--   $$
--
--   where $\bar u^n_{x^*,y}$ is the root $u$ of $N^n_{x^*}I'(u;\theta^n_{x^*})+N^n_yI'(u;\theta^n_y)=0$ between the two sample means.
--
--   So BOLD satisfies the total balance condition (5) asymptotically along this run. The platform's general version `bold_total_balance_of_consistent_strict` requires the parameter-space convention, which Bernoulli outputs violate: a sample mean can equal $0$ or $1$.
--
--   **Formalization Note** The balance sum is `balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar`, a value in $[0,\infty]$; convergence is in the order topology of $[0,\infty]$. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, p. 3374, Theorem 3 (total balance condition (5)); Figure 1 (BOLD algorithm), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_total_balance_of_consistent_bernoulli
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) atTop
      (𝓝 1) := by sorry

end BOLDSelect.Balance
