-- Prove2me | Theorems.hex_9d.hex_3b.Thm_BOLDSelect_Balance_starvation_window_algebra
-- name    : BOLDSelect.Balance.starvation_window_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:17:44.812253+00:00
-- url     : https://prove2.me/theorems/9d3b6534-0605-5e81-acc3-cf84f26a59e0
-- title:
--   Window inequality: samples between two samples of $z$ are $O(w\,t_0)$ under a strict starvation margin
-- statement:
--   This is the algebraic core of the window estimate behind Theorem 4. Its outline (p. 3375) says that the number of samples of $x^*$, and of every $y\neq z$, taken between two consecutive samples of a fixed suboptimal $z$ is $O(\sqrt{n\log\log n})$.
--
--   Fix constants $a,\ell^*,\ell_z,b_z>0$, $u_z\ge0$, $\beta\ge0$, $R\ge0$, $\kappa>0$, and a finite index set $Y$. For $y\in Y$ take $b_y>0$ and $u_y\ge0$. Then there are constants $G_0,G_1$ with the following property.
--
--   Let $t_0\ge1$, $w\ge0$, $k^*\ge0$, and for $y\in Y$ let $k_y$ and $\rho_y\in[0,R]$ be reals. Assume:
--
--   1. (*individual balance inequality*) for every $y\in Y$,
--   $$
--   k_y\le 1+\frac{u_y^2}{b_y}\Big(\frac{\rho_y\,a\,k^*}{(\ell^*)^2}+\frac{R\,b_z}{\ell_z^2}+w\,t_0\Big(\frac{a}{\ell^*}+\frac{b_z}{\ell_z}\Big)\Big);
--   $$
--   2. (*total balance band*)
--   $$
--   k^*\le\frac{a}{\ell^*}\sum_{y\in Y}\frac{u_y k_y}{b_y}+\frac{a(2u_z+1)}{2\ell^*b_z}+\frac{a\beta}{\ell^*};
--   $$
--   3. (*starvation margin*)
--   $$
--   \frac{a^2}{(\ell^*)^3}\sum_{y\in Y}\frac{u_y^3\rho_y}{b_y^2}\le1-\kappa.
--   $$
--
--   Then
--   $$
--   k^*+\sum_{y\in Y}k_y+1\le G_0+G_1\,w\,t_0 .
--   $$
--
--   In the intended application the window starts at a time $t_0$ when $z$ is sampled. Here $k^*$ and $k_y$ count the samples of $x^*$ and of $y\neq z,x^*$ before $z$ is sampled again. $a=\lambda_{x^*}^2$, $b_y=\lambda_y^2$, and $\ell^*t_0$, $\ell_zt_0$, $u_yt_0$ are lower and upper bounds on the sample sizes. $\rho_y$ is the empirical ratio $(\theta_{x^*}-\theta_y)^2/(\theta_{x^*}-\theta_z)^2$, kept only where it exceeds $1$. Hypothesis 1 comes from the two argmin comparisons (13) at the start of the window and at the last sample of $y$. Hypothesis 2 comes from the total-balance band $|\sum_{x\ne x^*}N_x^2/\lambda_x^2-N_{x^*}^2/\lambda_{x^*}^2|=O(t)$. Hypothesis 3 is the strict margin of `normal_starvation_margin` at the optimal allocation, which survives perturbation. With $w=O(\sqrt{\log\log t_0/t_0})$ (the law of the iterated logarithm), the conclusion bounds the gap between consecutive samples of $z$ by $O(\sqrt{t_0\log\log t_0})$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 4, p. 3375 (number of samples of x* and of any y != z between two samples of z is O(sqrt(n loglog n))); conditions (7)-(8), p. 3371; rule (13), p. 3372.

import Mathlib

namespace BOLDSelect.Balance

theorem starvation_window_algebra {ι : Type*} (Y : Finset ι) (a lst lz bz uz β κ Rmax : ℝ) (b u : ι → ℝ)
    (ha : 0 < a) (hlst : 0 < lst) (hlz : 0 < lz) (hbz : 0 < bz) (hb : ∀ y ∈ Y, 0 < b y)
    (hu : ∀ y ∈ Y, 0 ≤ u y) (hκ : 0 < κ) (hR : 0 ≤ Rmax) (hβ : 0 ≤ β) (huz : 0 ≤ uz) :
    ∃ G0 G1 : ℝ, ∀ (t0 kst w : ℝ) (k ρp : ι → ℝ), 1 ≤ t0 → 0 ≤ w → 0 ≤ kst →
      (∀ y ∈ Y, 0 ≤ ρp y ∧ ρp y ≤ Rmax) →
      (∀ y ∈ Y, k y ≤ 1 + u y ^ 2 / b y *
        (ρp y * a * kst / lst ^ 2 + Rmax * bz / lz ^ 2 + w * t0 * (a / lst + bz / lz))) →
      kst ≤ a / lst * ∑ y ∈ Y, u y * k y / b y + a * (2 * uz + 1) / (2 * lst * bz) +
        a * β / lst →
      a ^ 2 / lst ^ 3 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2 ≤ 1 - κ →
      kst + ∑ y ∈ Y, k y + 1 ≤ G0 + G1 * w * t0 := by sorry

end BOLDSelect.Balance
