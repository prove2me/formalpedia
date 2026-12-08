-- Prove2me | Theorems.hex_a6.hex_c0.Thm_BOLDSelect_Balance_bold_individual_balance_of_gaps_poisson
-- name    : BOLDSelect.Balance.bold_individual_balance_of_gaps_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:57:04.231619+00:00
-- url     : https://prove2.me/theorems/a6c0a416-c11c-58f2-8c3d-ea3401098c80
-- title:
--   Poisson BOLD, Theorem 4 core: individual balance along a consistent run with sublinear gaps
-- statement:
--   The deterministic core of Theorem 4 of the paper, for Poisson outputs: along a consistent BOLD run whose suboptimal alternatives are sampled in every final stretch of length proportional to $n$, the individual balance conditions hold asymptotically.
--
--   Let there be $M>2$ alternatives with Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$, with distinct true means $\mu_x>0$. Let $x^*$ be the alternative with the strictly largest true mean. Fix one sample path and assume:
--
--   1. the observations of every alternative satisfy the strong law, $\frac1k\sum_{j<k}W^{j}_x\to\mu_x$;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1), started from an arbitrary $\theta^0$, that is consistent, i.e. $N^n_x\to\infty$ for every $x$;
--   3. for every $z\ne x^*$ and every $\varepsilon>0$, for all large $n$ there is a stage $t$ with $(1-\varepsilon)n\le t\le n$ and $x^t=z$.
--
--   Then for any $y,z\ne x^*$,
--
--   $$
--   \lim_{n\to\infty}\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}=1,
--   $$
--
--   where $\Gamma^n_{x^*,y}=N^n_{x^*}I(\bar u;\theta^n_{x^*})+N^n_yI(\bar u;\theta^n_y)$ is evaluated at the solution $\bar u$ of (10) for the current sample sizes and sample means.
--
--   So the individual balance conditions (6) hold asymptotically. The platform's general version `bold_individual_balance_of_gaps` requires the parameter-space convention, which Poisson outputs violate: a sample mean can equal $0$.
--
--   **Formalization Note** $\Gamma$ is `gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y`, a value in $[0,\infty]$; the ratio is taken in $[0,\infty]$. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, p. 3375, Theorem 4 (individual balance conditions (6)) and the discussion of its proof; Figure 1 (BOLD algorithm), p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_individual_balance_of_gaps_poisson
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
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop)
    (hgap : ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z) :
    ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      Tendsto (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
