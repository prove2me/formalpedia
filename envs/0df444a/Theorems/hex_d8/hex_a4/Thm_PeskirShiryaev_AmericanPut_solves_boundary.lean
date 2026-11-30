-- Prove2me | Theorems.hex_d8.hex_a4.Thm_PeskirShiryaev_AmericanPut_solves_boundary
-- name    : PeskirShiryaev.AmericanPut.solves_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:45.835423+00:00
-- url     : https://prove2.me/theorems/d8a4facc-5e5c-47ac-9a98-4165d5a3102d
-- title:
--   The American put boundary solves the free-boundary equation
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). The boundary $b$ satisfies, for every $t\in[0,T]$,
--
--   $$K-b(t)=e^{-r(T-t)}\int_0^K F(T-t,b(t),K-z)\,dz+rK\int_0^{T-t}e^{-ru}F\big(u,b(t),b(t+u)\big)\,du,$$
--
--   i.e. `M.Solves M.boundary`. This is (25.2.38)-(25.2.39), obtained by inserting $x=b(t)$ into the early-exercise-premium representation (25.2.36).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, (25.2.37)-(25.2.39), pp. 385-386

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem solves_boundary {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    M.Solves M.boundary := by sorry

end PeskirShiryaev.AmericanPut
