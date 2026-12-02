-- Prove2me | Theorems.hex_a3.hex_71.Thm_BOLDSelect_Balance_bold_normal_optimal_rate_lil
-- name    : BOLDSelect.Balance.bold_normal_optimal_rate_lil
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:04:56.674032+00:00
-- url     : https://prove2.me/theorems/a3713c9c-4619-5516-83e0-d37bbeb3f0cf
-- title:
--   Normal BOLD: $|\Gamma^n_{x^*,x}/n-\Gamma^*|=O(\sqrt{\log\log n/n})$ a.s.
-- statement:
--   **Normal BOLD learns the optimal large-deviations rate at the law-of-the-iterated-logarithm speed.**
--
--   Consider $M>2$ alternatives with independent normal observations $W_{x,k}\sim\mathcal N(\mu_x,\lambda_x^2)$, where the variances $\lambda_x^2>0$ are known. The means $\mu_x$ are distinct, and $x^*$ is the unique best alternative. Let $N^n_x$ and $\theta^n_x$ be the sample counts and sample means produced by the BOLD algorithm after $n$ steps, started from an arbitrary initial vector $\theta^0$. Let
--   $$\Gamma^n_{x^*,x}=N^n_{x^*}I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})+N^n_xI_x(u^n_{x^*,x};\theta^n_x)$$
--   be the plug-in pairwise rate (11).
--
--   Then there is an allocation $\alpha$ with the following properties:
--
--   1. $\alpha_x>0$ for every $x$, and $\sum_x\alpha_x=1$.
--   2. $\alpha$ satisfies the normal optimality conditions (7) and (8):
--   $$\frac{\alpha_{x^*}^2}{\lambda_{x^*}^2}=\sum_{x\ne x^*}\frac{\alpha_x^2}{\lambda_x^2},$$
--   and the quantities $\dfrac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}$ are equal for all $x\ne x^*$.
--   3. Almost surely there is a constant $C$ such that, for all sufficiently large $n$ and every $x\ne x^*$,
--   $$\left|\frac{\Gamma^n_{x^*,x}}{n}-\frac{(\mu_x-\mu_{x^*})^2}{2\left(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\right)}\right|\le C\sqrt{\frac{\log\log n}{n}}.$$
--
--   By (8), the limit in item 3 is the same for every $x\ne x^*$. It is the optimal value $\Gamma^*$ of the convex program (2), which is the best achievable exponential decay rate of the probability of incorrect selection. The theorem therefore strengthens the convergence $\Gamma^n_{x^*,x}/n\to\Gamma^*$, implicit in the paper's claim that BOLD learns the optimal allocation. It adds an explicit almost-sure rate of order $\sqrt{\log\log n/n}$, which matches the law of the iterated logarithm for the sample means.
--
--   **Formalization Note.** $\Gamma^n_{x^*,x}$ is the `gammaRate` of the platform definitions. It is valued in $[0,\infty]$ and converted to a real number with `toReal`; it is finite here because both sample counts are eventually positive. The variances are `s x` $=\lambda_x^2$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, rate (11) p. 3372, optimality conditions (7)-(8) p. 3371, convex program (2) p. 3370; Theorems 3-4 and the discussion that BOLD learns the optimal allocation, pp. 3373-3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_normal_optimal_rate_lil
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ) ∧
      (∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y)) ∧
      ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin M, x ≠ xstar →
        |(gammaRate Fam (sampleCount (fun m => X m ω) n)
              (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x).toReal / n -
          (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))| ≤
          C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
