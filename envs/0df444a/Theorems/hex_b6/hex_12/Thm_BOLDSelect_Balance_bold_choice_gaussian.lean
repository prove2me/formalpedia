-- Prove2me | Theorems.hex_b6.hex_12.Thm_BOLDSelect_Balance_bold_choice_gaussian
-- name    : BOLDSelect.Balance.bold_choice_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:23:51.382861+00:00
-- url     : https://prove2.me/theorems/b6120055-b605-5e4a-899d-a519a39e3c66
-- title:
--   The BOLD rule for normal distributions: (12) becomes (14), (13) becomes (15)
-- statement:
--   This is the explicit form of the BOLD allocation rule (Figure 1) for normal sampling distributions.
--
--   Let each alternative $x$ have the normal sampling family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Consider a state of the algorithm with sample sizes $N_x>0$ for every $x$ and sample means $\theta_x$, and suppose the sample means have a unique maximizer $b$ (so Step 1 does not apply and $b=x^{*,n}$). Then an alternative $c$ is a choice allowed by Figure 1 at this state if and only if:
--
--   1. if $\displaystyle\Bigl(\frac{N_b}{\lambda_b}\Bigr)^2<\sum_{x\neq b}\Bigl(\frac{N_x}{\lambda_x}\Bigr)^2$ (condition (14)), then $c=b$;
--   2. otherwise $c\neq b$, and $c$ minimizes
--   $$
--   \frac{(\theta_x-\theta_b)^2}{\lambda_b^2/N_b+\lambda_x^2/N_x}
--   $$
--   over $x\neq b$ (rule (15)).
--
--   This is the statement of the source that in the normal case test (12) becomes (14) and the argmin (13) becomes (15). In particular, the normal BOLD rule needs no root-finding.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x` $=\lambda_x^2$; "allowed choice" is the predicate `BOLDChoice`, and the unique maximizer is expressed as `argmaxSet θ = {b}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, Figure 1 and the normal forms (14)-(15), p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_choice_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    BOLDChoice Fam N θ c ↔
      (((N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x) → c = b) ∧
      (¬ ((N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (θ c - θ b) ^ 2 / ((s b : ℝ) / N b + (s c : ℝ) / N c) ≤
            (θ x - θ b) ^ 2 / ((s b : ℝ) / N b + (s x : ℝ) / N x)) := by sorry

end BOLDSelect.Balance
