-- Prove2me | Theorems.hex_c5.hex_bd.Thm_BOLDSelect_Balance_gammaRate_mono_counts_gamma
-- name    : BOLDSelect.Balance.gammaRate_mono_counts_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:43.890049+00:00
-- url     : https://prove2.me/theorems/c5bdfc10-4e1d-5017-9a0a-139635cef38a
-- title:
--   Gamma: the BOLD rate (11) is monotone in the sample counts
-- statement:
--   For gamma outputs with known shapes, the BOLD rate (11) is monotone in the sample counts: with the sample means held fixed, adding samples to either alternative never decreases $\Gamma_{x,y}$.
--
--   Let every alternative $z$ have gamma outputs with known shape $k_z>0$ and mean $\theta>0$, i.e. rate $k_z/\theta$. Fix positive sample means $\theta_x,\theta_y>0$, and let $N,N'$ be count vectors with $N_x\le N'_x$ and $N_y\le N'_y$. Write
--   $$\Gamma_{x,y}(N)=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y),$$
--   where $u_{x,y}=u_{x,y}(N,\theta)$ solves (10) and $I_z(u;\theta)=k_z\big(\frac u\theta-1-\log\frac u\theta\big)$ for $u>0$. Then
--   $$\Gamma_{x,y}(N)\le\Gamma_{x,y}(N').$$
--
--   This is the mechanism behind the selection rule (13) (p. 3372): sampling the alternative $x$ with the smallest $\Gamma^n_{x^*,x}$ raises that value, which pushes all $\Gamma^n_{x^*,x}$ to grow at the same rate. The statement covers every count vector, including those with $N_x=0$ or $N_y=0$.
--
--   **Formalization Note** $\Gamma_{x,y}(N)$ is `gammaRate Fam N θ x y` in $[0,\infty]$, computed with the platform's root of (10). The family is $\theta\mapsto$ `gammaMeasure (k z) (k z / θ)` for $\theta>0$ and the Dirac mass at $\theta$ otherwise; only positive means enter the statement.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the selection rule (13), which samples the x with the smallest Gamma^n_(x*,x) so that all Gamma^n_(x*,x) grow at the same rate; gamma family with known shapes

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_mono_counts_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by sorry

end BOLDSelect.Balance
