-- Prove2me | Theorems.hex_bf.hex_9f.Thm_BOLDSelect_Balance_root_stability_bernoulli
-- name    : BOLDSelect.Balance.root_stability_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:51:48.563063+00:00
-- url     : https://prove2.me/theorems/bf9f6a78-d3a8-5b7f-bf37-eb815ef0c121
-- title:
--   Bernoulli: stability of the BOLD root $u_{x,y}$ of (10)
-- statement:
--   For Bernoulli sampling distributions, the solution $u_{x,y}$ of equation (10) moves only slightly when the sample sizes grow by a few samples and the sample means change slightly. The bound is measured on the log-odds scale.
--
--   Let every alternative have Bernoulli outputs, and write $\operatorname{logit}t=\log\frac{t}{1-t}$ for $t\in(0,1)$. Let $N\le N'$ be two vectors of sample counts, compared at $x$ and $y$, with $N_x,N_y\ge1$. Let $\theta,\theta'$ be two vectors of sample means lying in $(0,1)$ at $x$ and $y$. Write $u_{x,y}(N,\theta)$ for the solution of (10). Then
--   $$
--   \big|\operatorname{logit}u_{x,y}(N',\theta')-\operatorname{logit}u_{x,y}(N,\theta)\big|\le\max\big(|\operatorname{logit}\theta'_x-\operatorname{logit}\theta_x|,|\operatorname{logit}\theta'_y-\operatorname{logit}\theta_y|\big)+\frac{(N'_x-N_x)+(N'_y-N_y)}{N_x+N_y}\,|\operatorname{logit}\theta_x-\operatorname{logit}\theta_y| .
--   $$
--
--   This is the Bernoulli form of the second step in the proof outline of Theorem 3 (p. 3375): small changes from time $n$ to time $n+m$ produce small changes from $u^n_{x^*,x}$ to $u^{n+m}_{x^*,x}$. Bernoulli outputs are the paper's motivating discrete case (pp. 3372–3373). The reason for the bound is that $\operatorname{logit}u_{x,y}$ is the $(N_x,N_y)$-weighted average of $\operatorname{logit}\theta_x$ and $\operatorname{logit}\theta_y$.
--
--   **Formalization Note** `root Fam N θ x y` is the platform's solution of (10) in `uIcc (θ x) (θ y)`; its closed form is `root_bernoulli`. The family is $\theta\mapsto(1-\theta)\delta_0+\theta\delta_1$ with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3 eq. (10) and Section 4, p. 3375, proof outline of Theorem 3: small changes from time n to n+m produce small changes from u^n_(x*,x) to u^(n+m)_(x*,x); Bernoulli family analogue of root_stability_gaussian

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem root_stability_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1)
    (hθx' : 0 < θ' x ∧ θ' x < 1) (hθy' : 0 < θ' y ∧ θ' y < 1)
    (hx : 0 < N x) (hy : 0 < N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |Real.log (root Fam N' θ' x y / (1 - root Fam N' θ' x y)) -
        Real.log (root Fam N θ x y / (1 - root Fam N θ x y))| ≤
      max |Real.log (θ' x / (1 - θ' x)) - Real.log (θ x / (1 - θ x))|
          |Real.log (θ' y / (1 - θ' y)) - Real.log (θ y / (1 - θ y))| +
        (((N' x : ℝ) - N x) + ((N' y : ℝ) - N y)) / ((N x : ℝ) + N y) *
          |Real.log (θ x / (1 - θ x)) - Real.log (θ y / (1 - θ y))| := by sorry

end BOLDSelect.Balance
