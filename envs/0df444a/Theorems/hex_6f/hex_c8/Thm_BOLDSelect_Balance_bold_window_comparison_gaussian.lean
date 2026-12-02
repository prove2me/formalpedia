-- Prove2me | Theorems.hex_6f.hex_c8.Thm_BOLDSelect_Balance_bold_window_comparison_gaussian
-- name    : BOLDSelect.Balance.bold_window_comparison_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:08.496153+00:00
-- url     : https://prove2.me/theorems/6fc8acc0-aa7d-5360-bf16-649f7af306cf
-- title:
--   Normal BOLD: two-time argmin comparison for samples of $y$ between samples of $z$
-- statement:
--   This lemma turns two applications of the argmin rule (13) of BOLD into a deterministic comparison inequality for normal sampling distributions. It is the first ingredient of the Theorem 4 outline (p. 3375): it bounds the number of samples of some $y\neq z$ taken between two samples of $z$.
--
--   Let $F_x=\mathcal N(\theta,\lambda_x^2)$ with known variances $\lambda_x^2>0$, and let $x^0,x^1,\dots$ be a run of BOLD. Write $N^t_x$ for the sample sizes and $\theta^t_x$ for the sample means at stage $t$. Take times $t_0$ and $t_1$ such that:
--
--   1. at both times $\theta^t$ has the unique maximiser $b$, and all sample sizes are positive;
--   2. BOLD samples $z\neq b$ at $t_0$ and $y\neq b$ at $t_1$.
--
--   Set
--   $$
--   \rho=\frac{(\theta^{t_0}_y-\theta^{t_0}_b)^2}{(\theta^{t_0}_z-\theta^{t_0}_b)^2},\qquad
--   \rho'=\frac{(\theta^{t_1}_y-\theta^{t_1}_b)^2}{(\theta^{t_1}_z-\theta^{t_1}_b)^2}.
--   $$
--   Then
--   $$
--   \frac{\lambda_y^2}{N^{t_0}_y}-\frac{\lambda_y^2}{N^{t_1}_y}
--   \le(\rho-1)\Big(\frac{\lambda_b^2}{N^{t_0}_b}-\frac{\lambda_b^2}{N^{t_1}_b}\Big)
--   +\rho\Big(\frac{\lambda_z^2}{N^{t_0}_z}-\frac{\lambda_z^2}{N^{t_1}_z}\Big)
--   +(\rho-\rho')\Big(\frac{\lambda_b^2}{N^{t_1}_b}+\frac{\lambda_z^2}{N^{t_1}_z}\Big).
--   $$
--
--   In the window argument, $t_0$ is a sample of $z$ and $t_1$ is the last sample of $y$ before $z$ is sampled again. Then $N^{t_1}_z=N^{t_0}_z+1$, and the left side is $\lambda_y^2(k_y-1)/(N^{t_0}_yN^{t_1}_y)$, where $k_y$ is the number of samples of $y$ in the window. Together with the law of the iterated logarithm for $\rho-\rho'$, this gives hypothesis 1 of `starvation_window_algebra`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD rule (13) and Figure 1, p. 3372; proof outline of Theorem 4, p. 3375 (number of samples of any y != z between two samples of z).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_window_comparison_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b y z : Fin M) (hyb : y ≠ b) (hzb : z ≠ b) (t0 t1 : ℕ)
    (hb0 : argmaxSet (sampleMean θ0 w xs t0) = {b})
    (hb1 : argmaxSet (sampleMean θ0 w xs t1) = {b})
    (hN0 : ∀ x, 0 < sampleCount xs t0 x) (hN1 : ∀ x, 0 < sampleCount xs t1 x)
    (hz0 : xs t0 = z) (hy1 : xs t1 = y) :
    (s y : ℝ) / sampleCount xs t0 y - (s y : ℝ) / sampleCount xs t1 y ≤
      ((sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 - 1) *
        ((s b : ℝ) / sampleCount xs t0 b - (s b : ℝ) / sampleCount xs t1 b) +
      (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 *
        ((s z : ℝ) / sampleCount xs t0 z - (s z : ℝ) / sampleCount xs t1 z) +
      ((sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 -
        (sampleMean θ0 w xs t1 y - sampleMean θ0 w xs t1 b) ^ 2 /
          (sampleMean θ0 w xs t1 z - sampleMean θ0 w xs t1 b) ^ 2) *
        ((s b : ℝ) / sampleCount xs t1 b + (s z : ℝ) / sampleCount xs t1 z) := by sorry

end BOLDSelect.Balance
