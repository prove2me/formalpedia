-- Prove2me | Theorems.hex_d5.hex_05.Thm_PeskirShiryaev_AmericanPut_smooth_fit_right
-- name    : PeskirShiryaev.AmericanPut.smooth_fit_right
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:14.938865+00:00
-- url     : https://prove2.me/theorems/d505980d-e524-5a29-8e14-101b2a38e9d0
-- title:
--   Smooth fit at the American put boundary (right derivative)
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). Let $b$ be the boundary and let $0\le t<T$ with $b(t)>0$. Then
--
--   $$\lim_{\varepsilon\downarrow0}\frac{V(t,b(t)+\varepsilon)-V(t,b(t))}{\varepsilon}=-1 .$$
--
--   Since $V=G$ on $(0,b(t)]$, this is the smooth-fit condition (25.2.28): $x\mapsto V(t,x)$ is differentiable at $b(t)$ with derivative $G'(b(t))=-1$.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2 paragraph 4, (25.2.15)-(25.2.19) and (25.2.28), pp. 381-382

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem smooth_fit_right {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ)
    (ht : t ∈ Set.Ico 0 M.T) (hb : 0 < M.boundary t) :
    Filter.Tendsto
      (fun ε => (M.value t (M.boundary t + ε) - M.value t (M.boundary t)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by sorry

end PeskirShiryaev.AmericanPut
