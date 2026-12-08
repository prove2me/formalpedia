-- Prove2me | Theorems.hex_86.hex_34.Thm_BOLDSelect_Balance_bold_suboptimal_sampled_in_windows_bernoulli
-- name    : BOLDSelect.Balance.bold_suboptimal_sampled_in_windows_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:59:36.152685+00:00
-- url     : https://prove2.me/theorems/86343d50-0095-5f4d-b905-434c4d13ebb9
-- title:
--   Bernoulli BOLD: some suboptimal alternative is sampled in every window $[(1-\varepsilon)n,n]$
-- statement:
--   This is the pathwise $o(n)$ form of the "similar, symmetric argument" in the paper's proof of Theorem 3, for Bernoulli outputs: the number of consecutive stages at which only the best alternative $x^*$ is sampled is small compared with $n$.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$, with distinct true means $0<\mu_x<1$; let $x^*$ be the alternative with the strictly largest mean. Fix one sample path and assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean, $\frac1k\sum_{j<k}W^j_x\to\mu_x$;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1), started from an arbitrary $\theta^0$, in which every alternative is sampled infinitely often (consistency).
--
--   Then for every $\varepsilon>0$ and all sufficiently large $n$, some suboptimal alternative is sampled at a stage of the window $[(1-\varepsilon)n,\,n]$:
--
--   $$
--   \exists\,t\in[(1-\varepsilon)n,\,n]:\qquad x^t\neq x^* .
--   $$
--
--   Together with the companion result for $x^*$, this shows that along consistent paths the level crossings of $\Delta^n$ happen in windows that are short relative to $n$. The platform's general version `bold_suboptimal_sampled_in_windows` requires the parameter-space convention, which Bernoulli outputs violate: a sample mean can equal $0$ or $1$. It also assumes strict convexity of the rate functions; for Bernoulli outputs this holds automatically.
--
--   **Formalization Note** The run is `IsBOLD Fam θ0 w xs`. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 3, p. 3374 ('a similar, symmetric argument can be made for the case where x^n != x* and Delta^n crosses the level 1 from below'). Pathwise o(n) version; Figure 1 (BOLD algorithm), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_suboptimal_sampled_in_windows_bernoulli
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
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t ≠ xstar := by sorry

end BOLDSelect.Balance
