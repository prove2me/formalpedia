-- Prove2me | Theorems.hex_b1.hex_2f.Thm_PeskirShiryaev_AmericanPut_stock_cdf
-- name    : PeskirShiryaev.AmericanPut.stock_cdf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:44.898407+00:00
-- url     : https://prove2.me/theorems/b12fef39-edc7-493e-a7e8-0df4555b8399
-- title:
--   Distribution function of the geometric Brownian stock
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For $u>0$, $x\ge0$ and real $y$,
--
--   $$P\big(X^x_u\le y\big)=F(u,x,y),$$
--
--   where $F$ is the platform's transition kernel `transitionCDF`: for $x>0$ and $y>0$, $F(u,x,y)=\Phi\big((\log(y/x)-\gamma u)/(\sigma\sqrt u)\big)$ with $\Phi$ the standard normal distribution function; $F(u,x,y)=0$ for $x>0\ge y$; and $F(u,0,y)=\mathbf 1_{\{0\le y\}}$. This is the explicit Gaussian computation that turns (25.2.38) into (25.2.39).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, passage from (25.2.38) to (25.2.39), p. 386

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem stock_cdf {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u x y : ℝ)
    (hu : 0 < u) (hx : 0 ≤ x) :
    (M.P {ω | M.stock x u.toNNReal ω ≤ y}).toReal = M.transitionCDF u x y := by sorry

end PeskirShiryaev.AmericanPut
