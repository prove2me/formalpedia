-- Prove2me | Theorems.hex_8c.hex_f9.Thm_PeskirShiryaev_AmericanPut_exp_sampling
-- name    : PeskirShiryaev.AmericanPut.exp_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:05.130563+00:00
-- url     : https://prove2.me/theorems/8cf92381-d9b5-57e4-a3b5-a7de046e79f0
-- title:
--   Optional sampling of the discounted stock price
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). A random time $\tau\ge0$ is called *optional* when $\{\tau<s\}\in\mathcal F_s$ for every $s\ge0$; every stopping time is optional. For every real $x$, every $T_0\ge0$ and every optional time $\tau\le T_0$,
--
--   $$E\big[e^{-r\tau}X^x_\tau\big]=x .$$
--
--   The discounted stock $e^{-rs}X^x_s=x\exp(\sigma B_s-\sigma^2 s/2)$ is a martingale ("the martingale property of $\exp(\sigma B_t-(\sigma^2/2)t)$", p. 381), and this is its optional sampling identity. Combined with $e^{-r\tau}K=K-rK\int_0^\tau e^{-ru}du$ it gives the identity for $e^{-r\tau}(K-X_\tau)$ used in (25.2.56)-(25.2.58).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, martingale property used in (25.2.14) and (25.2.56)-(25.2.58), pp. 381, 389-390

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem exp_sampling {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (T0 : ℝ≥0)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Real.exp (-M.r * τ ω) * M.stock x (τ ω) ω ∂M.P = x := by sorry

end PeskirShiryaev.AmericanPut
