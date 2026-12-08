-- Prove2me | Theorems.hex_c6.hex_de.Thm_BOLDSelect_Balance_bold_same_order_of_consistent_bernoulli
-- name    : BOLDSelect.Balance.bold_same_order_of_consistent_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:51:05.643268+00:00
-- url     : https://prove2.me/theorems/c6dea0dd-d0d1-586d-b326-bb04a18b6974
-- title:
--   Bernoulli BOLD, Theorem 2 along a consistent run: all sample sizes are of the same order
-- statement:
--   Theorem 2 of the paper for Bernoulli outputs, along a single consistent run: BOLD allocates $\Theta(n)$ samples to every alternative.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)$ is the Bernoulli Kullback–Leibler divergence, and with distinct success probabilities $\mu_x\in(0,1)$. Along the given path, the observations $W^k_x$ satisfy the strong law $\frac1k\sum_{j<k}W^j_x\to\mu_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on this path, started from an arbitrary initial vector $\theta^0$. Suppose the run is consistent, that is, $N^n_x\to\infty$ for every $x$ (the conclusion of Theorem 1). Then for any two alternatives $x$ and $y$,
--
--   $$
--   \limsup_{n\to\infty}\frac{N^n_x}{N^n_y}<\infty .
--   $$
--
--   The platform's general version `bold_same_order_of_consistent` requires the parameter-space convention, which Bernoulli outputs violate: a sample mean can equal $0$ or $1$, which lie outside the interior of the parameter range. The proof here replaces each family-dependent step of the general argument with its Bernoulli counterpart. These are the comparison of the balance term with the sample-size ratio (both directions), and the bounds $c\min\{N_x,N_y\}\le\Gamma_{x,y}\le C\,N_y$.
--
--   **Formalization Note** The run is `IsBOLD Fam θ0 w xs`; sample sizes are `sampleCount xs n` and sample means `sampleMean θ0 w xs n`. Ratios of counts are taken in $[0,\infty]$. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, p. 3374, Theorem 2 (and the discussion preceding it); Figure 1 (BOLD algorithm), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_same_order_of_consistent_bernoulli
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ x y : Fin M,
      limsup (fun n => (sampleCount xs n x : ℝ≥0∞) / (sampleCount xs n y : ℝ≥0∞)) atTop < ⊤ := by sorry

end BOLDSelect.Balance
