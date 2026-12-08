-- Prove2me | Theorems.hex_ca.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts_poisson
-- name    : BOLDSelect.Balance.gammaRate_mono_counts_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:08:50.007162+00:00
-- url     : https://prove2.me/theorems/ca0acf32-ab0b-57a7-ad69-1050c833b216
-- title:
--   Poisson: the BOLD rate (11) is monotone in the sample counts
-- statement:
--   For Poisson outputs, the BOLD rate (11) is monotone in the sample counts: with the sample means held fixed, adding samples to either alternative never decreases $\Gamma_{x,y}$.
--
--   Let every alternative have Poisson outputs. Fix positive sample means $\theta_x,\theta_y>0$, and let $N,N'$ be count vectors with $N_x\le N'_x$ and $N_y\le N'_y$. Write
--   $$\Gamma_{x,y}(N)=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y),$$
--   where $u_{x,y}=u_{x,y}(N,\theta)$ solves (10) and $I_z(u;\theta)=u\log\frac u\theta-u+\theta$. Then
--   $$\Gamma_{x,y}(N)\le\Gamma_{x,y}(N').$$
--
--   This is the mechanism behind the selection rule (13) (p. 3372): sampling the alternative $x$ with the smallest $\Gamma^n_{x^*,x}$ raises that value, which pushes all $\Gamma^n_{x^*,x}$ to grow at the same rate. The statement covers every count vector, including those with $N_x=0$ or $N_y=0$. Poisson outputs fall outside the parameter-space hypothesis used by several general platform results, so the proof here is direct.
--
--   **Formalization Note** $\Gamma_{x,y}(N)$ is `gammaRate Fam N θ x y` in $[0,\infty]$, computed with the platform's root of (10). The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the selection rule (13), which samples the x with the smallest Gamma^n_(x*,x) so that all Gamma^n_(x*,x) grow at the same rate; Poisson family

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_mono_counts_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by sorry

end BOLDSelect.Balance
