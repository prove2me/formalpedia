-- Prove2me | Theorems.hex_6f.hex_9a.Thm_BOLDSelect_Balance_bold_sampling_gaps_of_consistent_bernoulli
-- name    : BOLDSelect.Balance.bold_sampling_gaps_of_consistent_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:08:10.735956+00:00
-- url     : https://prove2.me/theorems/6f9a5cd9-37b2-56da-8f90-0021d35d2ad2
-- title:
--   Bernoulli BOLD: every suboptimal alternative is sampled in every window $[(1-\varepsilon)n,n]$
-- statement:
--   This is a pathwise $o(n)$ form of the sampling-gap bounds in the paper's proof of Theorem 4, for Bernoulli outputs: every suboptimal alternative is sampled at least once in every window $[(1-\varepsilon)n,n]$ for large $n$.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$, with distinct true means $0<\mu_x<1$; let $x^*$ be the alternative with the strictly largest mean. Fix one sample path and assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean, $\frac1k\sum_{j<k}W^j_x\to\mu_x$;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1), started from an arbitrary $\theta^0$, in which every alternative is sampled infinitely often (consistency).
--
--   Then for every suboptimal $z\neq x^*$, every $\varepsilon>0$ and all sufficiently large $n$,
--
--   $$
--   \exists\,t\in[(1-\varepsilon)n,\,n]:\qquad x^t=z .
--   $$
--
--   The paper bounds the number of samples of $x^*$, and of any other $y$, between two samples of $z$ by $O(\sqrt{n\log\log n})$; the $o(n)$ form here is what the law of large numbers yields. Combined with `bold_individual_balance_of_gaps_bernoulli`, it gives Theorem 4 along consistent paths. The platform's general version `bold_sampling_gaps_of_consistent_strict` requires the parameter-space convention, which Bernoulli outputs violate: a sample mean can equal $0$ or $1$. It also assumes strict convexity of the rate functions; for Bernoulli outputs this holds automatically.
--
--   **Formalization Note** The run is `IsBOLD Fam θ0 w xs`. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 4, p. 3375 (bullets: samples of x* and of any y != z between two samples of a fixed z != x* are O(sqrt(n loglog n))). Pathwise o(n) version; Figure 1 (BOLD algorithm), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_sampling_gaps_of_consistent_bernoulli
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z := by sorry

end BOLDSelect.Balance
