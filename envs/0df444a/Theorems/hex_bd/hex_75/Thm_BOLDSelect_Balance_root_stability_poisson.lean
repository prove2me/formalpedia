-- Prove2me | Theorems.hex_bd.hex_75.Thm_BOLDSelect_Balance_root_stability_poisson
-- name    : BOLDSelect.Balance.root_stability_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:49:46.029584+00:00
-- url     : https://prove2.me/theorems/bd754ea9-123d-5c92-bcae-6ead8c70a345
-- title:
--   Poisson: stability of the BOLD root $u_{x,y}$ of (10)
-- statement:
--   For Poisson sampling distributions, the solution $u_{x,y}$ of equation (10) moves only slightly when the sample sizes grow by a few samples and the sample means change slightly. The bound is measured on the logarithmic scale.
--
--   Let every alternative have Poisson outputs (the member with mean $\theta>0$ is $\mathrm{Poisson}(\theta)$). Let $N\le N'$ be two vectors of sample counts, compared at $x$ and $y$, with $N_x+N_y\ge1$. Let $\theta,\theta'$ be two vectors of sample means, positive at $x$ and $y$. Write $u_{x,y}(N,\theta)$ for the solution of (10). Then
--   $$
--   \big|\log u_{x,y}(N',\theta')-\log u_{x,y}(N,\theta)\big|\le\max\big(|\log\theta'_x-\log\theta_x|,|\log\theta'_y-\log\theta_y|\big)+\frac{(N'_x-N_x)+(N'_y-N_y)}{N_x+N_y}\,|\log\theta_x-\log\theta_y| .
--   $$
--
--   This is the Poisson form of the second step in the proof outline of Theorem 3 (p. 3375): small changes from time $n$ to time $n+m$ produce small changes from $u^n_{x^*,x}$ to $u^{n+m}_{x^*,x}$. It parallels `root_stability_gaussian` and `root_stability_gamma`. The reason is that $\log u_{x,y}$ is the $(N_x,N_y)$-weighted average of $\log\theta_x$ and $\log\theta_y$.
--
--   **Formalization Note** `root Fam N θ x y` is the platform's solution of (10) in `uIcc (θ x) (θ y)`; its closed form comes from `gammaRate_poisson`. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3 eq. (10) and Section 4, p. 3375, proof outline of Theorem 3: small changes from time n to n+m produce small changes from u^n_(x*,x) to u^(n+m)_(x*,x); Poisson family analogue of root_stability_gaussian

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem root_stability_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x) (hθy : 0 < θ y) (hθx' : 0 < θ' x) (hθy' : 0 < θ' y)
    (hN : 0 < N x + N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |Real.log (root Fam N' θ' x y) - Real.log (root Fam N θ x y)| ≤
      max |Real.log (θ' x) - Real.log (θ x)| |Real.log (θ' y) - Real.log (θ y)| +
        (((N' x : ℝ) - N x) + ((N' y : ℝ) - N y)) / ((N x : ℝ) + N y) *
          |Real.log (θ x) - Real.log (θ y)| := by sorry

end BOLDSelect.Balance
