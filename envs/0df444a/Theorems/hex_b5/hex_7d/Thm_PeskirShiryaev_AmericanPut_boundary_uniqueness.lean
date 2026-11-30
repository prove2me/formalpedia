-- Prove2me | Theorems.hex_b5.hex_7d.Thm_PeskirShiryaev_AmericanPut_boundary_uniqueness
-- name    : PeskirShiryaev.AmericanPut.boundary_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:15:36.575215+00:00
-- url     : https://prove2.me/theorems/b57d4cb3-eb91-4664-aed2-01d201fdff6d
-- title:
--   Uniqueness of solutions of the American put boundary equation
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). Let $c:\mathbb R\to\mathbb R$ be continuous and nondecreasing on $[0,T]$ with $0<c(t)<K$ for $0<t<T$, and suppose $c$ solves the free-boundary equation (25.2.39) for all $t\in[0,T]$. Then $c=b$ on $[0,T]$, where $b$ is the optimal stopping boundary. This is the uniqueness claim of Theorem 25.3.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Theorem 25.3 and its proof, steps 1-9, pp. 386-391

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem boundary_uniqueness {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    ∀ c : ℝ → ℝ, M.Candidate c → M.Solves c → Set.EqOn c M.boundary (Set.Icc 0 M.T) := by sorry

end PeskirShiryaev.AmericanPut
