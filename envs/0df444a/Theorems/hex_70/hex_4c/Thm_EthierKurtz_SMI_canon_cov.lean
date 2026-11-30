-- Prove2me | Theorems.hex_70.hex_4c.Thm_EthierKurtz_SMI_canon_cov
-- name    : EthierKurtz.SMI.canon_cov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:39.022707+00:00
-- url     : https://prove2.me/theorems/704c3d3c-0517-5e7b-9b60-c920c14f7543
-- title:
--   Summable covariances and the long-run variance of a mixing stationary sequence
-- statement:
--   Let $\mu$ be a law on $\mathbb R^{\mathbb Z}$ satisfying the hypotheses `CanonHyp μ δ` of Theorem 3.1 of Ethier–Kurtz, Chapter 7 (shift invariance, centered coordinates in $L^{2+\delta}$, and $\sum_m\varphi_p(m)^{\delta/(1+\delta)}<\infty$ with $p=\frac{2+\delta}{1+\delta}$). Then the covariances $c_l=E_\mu[x_0x_l]$, $l\ge1$, form a summable series, and with $S_N=\sum_{k=1}^N x_k$,
--
--   $$
--   \lim_{N\to\infty}\frac1N E_\mu\big[S_N^2\big]=E_\mu[x_0^2]+2\sum_{l\ge1}E_\mu[x_0x_l]=\sigma^2 .
--   $$
--
--   This identifies the variance parameter of the limiting Brownian motion as the long-run variance, and in particular shows $\sigma^2\ge0$.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1, pp. 350–351 (convergence of the covariance series and the variance formula)

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_cov (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) :
    Summable (fun l : ℕ => ∫ x, x 0 * x ((l : ℤ) + 1) ∂μ) ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ)
      atTop (𝓝 (canonVar μ)) := by sorry

end EthierKurtz.SMI
