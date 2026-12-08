-- Prove2me | Theorems.hex_96.hex_db.Thm_BOLDSelect_Balance_bold_suboptimal_sampled_in_windows_poisson
-- name    : BOLDSelect.Balance.bold_suboptimal_sampled_in_windows_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:59:36.366783+00:00
-- url     : https://prove2.me/theorems/96db1e4a-7108-5a6a-a99a-b5dba3d0f88e
-- title:
--   Poisson BOLD: some suboptimal alternative is sampled in every window $[(1-\varepsilon)n,n]$
-- statement:
--   This is the pathwise $o(n)$ form of the "similar, symmetric argument" in the paper's proof of Theorem 3, for Poisson outputs: the number of consecutive stages at which only the best alternative $x^*$ is sampled is small compared with $n$.
--
--   Let there be $M>2$ alternatives with Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$, with distinct true means $\mu_x>0$; let $x^*$ be the alternative with the strictly largest mean. Fix one sample path and assume:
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
--   Together with the companion result for $x^*$, this shows that along consistent paths the level crossings of $\Delta^n$ happen in windows that are short relative to $n$. The platform's general version `bold_suboptimal_sampled_in_windows` requires the parameter-space convention, which Poisson outputs violate: a sample mean can equal $0$. It also assumes strict convexity of the rate functions; for Poisson outputs this holds automatically.
--
--   **Formalization Note** The run is `IsBOLD Fam θ0 w xs`. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 3, p. 3374 ('a similar, symmetric argument can be made for the case where x^n != x* and Delta^n crosses the level 1 from below'). Pathwise o(n) version; Figure 1 (BOLD algorithm), p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_suboptimal_sampled_in_windows_poisson
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t ≠ xstar := by sorry

end BOLDSelect.Balance
