-- Prove2me | Theorems.hex_91.hex_73.Thm_BOLDSelect_Balance_bold_bernoulli_never_resamples_zero_mean
-- name    : BOLDSelect.Balance.bold_bernoulli_never_resamples_zero_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:13:23.83954+00:00
-- url     : https://prove2.me/theorems/9173e408-8230-506a-a4c6-dcb6240ba52c
-- title:
--   Bernoulli BOLD never resamples an alternative whose sample mean is $0$
-- statement:
--   A boundary phenomenon of BOLD for Bernoulli outputs: an alternative whose sample mean is exactly $0$ is never chosen again while the current best sample mean lies in $(0,1)$.
--
--   Consider BOLD (Figure 1) with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$ for $\theta\in(0,1)$, while for $\theta=0$ the output is identically $0$ and $I(u;0)=+\infty$ for $u\neq0$, $I(0;0)=0$. Let $(N,\theta)$ be a state (sample sizes and sample means) and suppose:
--
--   1. $\arg\max_x\theta_x=\{b\}$ is a singleton and $0<\theta_b<1$;
--   2. an alternative $z\neq b$ has been sampled ($N_z>0$) and its sample mean is $\theta_z=0$;
--   3. some $y\neq b$ has $\Gamma_{b,y}<\infty$.
--
--   Then no choice that Figure 1 allows at this state samples $z$.
--
--   The reason is that every solution $u$ of (10) for the pair $(b,z)$ lies in $[0,\theta_b]$. If $u=0$, the $z$-term of the sum (12) is $I(0;\theta_b)/I(0;0)=+\infty$, so (12) holds and BOLD samples $b$. If $u>0$, then $\Gamma_{b,z}\ge N_z I(u;0)=+\infty$, so $z$ cannot attain the minimum in (13).
--
--   The paper notes that Step 1 is there to accommodate discrete distributions such as Bernoulli (p. 3372), and that Assumption 3 holds for Bernoulli (p. 3374). The lemma shows a different obstruction for Bernoulli outputs. A suboptimal alternative whose first observation is $0$ (an event of probability $1-\mu_z>0$) has sample mean $0$. As long as the other alternatives keep sample means in $(0,1)$, this lemma applies at every later stage, so the alternative is never sampled again, and the consistency $N^n_z\to\infty$ of Theorem 1 fails on that event.
--
--   **Formalization Note** The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$. Rates are $[0,\infty]$-valued Legendre transforms, $D$ is the derivative of the real part, and `root` is any solution of (10) in the closed interval between the two means (or $\theta_b$ if there is none), as in the platform definitions.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 (BOLD algorithm, eqs. (10)-(13)), p. 3372; remark on Step 1 and Bernoulli distributions, p. 3372; remark that Assumption 3 holds for Bernoulli, p. 3374; Theorem 1, p. 3374

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_bernoulli_never_resamples_zero_mean {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b z y : Fin M) (hargmax : argmaxSet θ = {b})
    (hθb : 0 < θ b ∧ θ b < 1) (hzb : z ≠ b) (hθz : θ z = 0) (hNz : 0 < N z)
    (hyb : y ≠ b) (hy : gammaRate Fam N θ b y ≠ ⊤) (c : Fin M) (hc : BOLDChoice Fam N θ c) :
    c ≠ z := by sorry

end BOLDSelect.Balance
