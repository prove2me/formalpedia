-- Prove2me | Theorems.hex_94.hex_d7.Thm_PeskirShiryaev_AmericanPut_optimal_entry
-- name    : PeskirShiryaev.AmericanPut.optimal_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:15:18.785869+00:00
-- url     : https://prove2.me/theorems/94d7b791-861f-4748-8393-7e2958a73bf8
-- title:
--   The first entry time into the stopping set is optimal
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For $t\in[0,T]$ and $x>0$ there is an admissible stopping time $\tau$ (so $\tau\le T-t$) such that
--
--   $$E\big[e^{-r\tau}G(X^x_\tau)\big]=V(t,x),$$
--
--   and $\tau$ is the first entry time of $(t+s,X^x_s)$ into the stopping set: for every path, $V(t+\tau,X^x_\tau)=G(X^x_\tau)$ and $V(t+u,X^x_u)>G(X^x_u)$ for all $u<\tau$. This is the optimality of $\tau_{\bar D}$ in (25.2.7).
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2 paragraph 2(i), (25.2.5)-(25.2.7), p. 379

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem optimal_entry {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t x : ℝ)
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) :
    ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ M.reward x τ = M.value t x ∧
      ∀ ω, M.value (t + τ ω) (M.stock x (τ ω) ω) = M.payoff (M.stock x (τ ω) ω) ∧
        ∀ u : ℝ≥0, u < τ ω →
          M.payoff (M.stock x u ω) < M.value (t + u) (M.stock x u ω) := by sorry

end PeskirShiryaev.AmericanPut
