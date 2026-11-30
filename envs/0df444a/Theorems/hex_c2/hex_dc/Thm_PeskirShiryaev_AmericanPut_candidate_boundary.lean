-- Prove2me | Theorems.hex_c2.hex_dc.Thm_PeskirShiryaev_AmericanPut_candidate_boundary
-- name    : PeskirShiryaev.AmericanPut.candidate_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:10.79018+00:00
-- url     : https://prove2.me/theorems/c2dc4c61-2a48-5509-8222-59855be8b1bd
-- title:
--   The American put boundary lies in the candidate class
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). The boundary $b(t)=\sup\{x\in[0,K]:V(t,x)=G(x)\}$ is continuous and nondecreasing on $[0,T]$ and satisfies $0<b(t)<K$ for $0<t<T$. This is (25.2.24)-(25.2.25)/(25.2.35), restricted to the class used in Theorem 25.3.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2 paragraph 5 and (25.2.24), (25.2.35), pp. 382-384

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem candidate_boundary {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    M.Candidate M.boundary := by sorry

end PeskirShiryaev.AmericanPut
