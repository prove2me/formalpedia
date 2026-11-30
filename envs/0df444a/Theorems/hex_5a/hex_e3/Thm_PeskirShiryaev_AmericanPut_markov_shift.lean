-- Prove2me | Theorems.hex_5a.hex_e3.Thm_PeskirShiryaev_AmericanPut_markov_shift
-- name    : PeskirShiryaev.AmericanPut.markov_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:58.946851+00:00
-- url     : https://prove2.me/theorems/5ae331ec-e434-562f-9c9a-ec3c55e8345f
-- title:
--   Markov property of Brownian motion at a deterministic time
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). Fix $s\ge0$ and let $W_u=B_{s+u}-B_s$ ($u\ge0$) be the Brownian path restarted at time $s$. Let $\Phi:\mathbb R\times\mathbb R^{[0,\infty)}\to\mathbb R$ be bounded and measurable for the product $\sigma$-algebra, let $Y$ be an $\mathcal F_s$-measurable real random variable, and let $A\in\mathcal F_s$. Then
--
--   $$\int_A \Phi(Y,W)\,dP=\int_A \varphi(Y)\,dP,\qquad \varphi(y)=E[\Phi(y,B)].$$
--
--   This is the (simple) Markov property of Brownian motion: the restarted path is a Brownian motion independent of $\mathcal F_s$, so conditioning on $\mathcal F_s$ amounts to freezing $Y$ and averaging over a fresh Brownian path. It is the basic tool used throughout Section 25.2 ("standard arguments based on the Markov property").
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2 (uses of the Markov property, pp. 379-392); standard, cf. Mathlib IsPreBrownianReal.indepFun_shift

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem markov_shift {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (s : ℝ≥0)
    (Φ : ℝ × (ℝ≥0 → ℝ) → ℝ) (hΦ : Measurable Φ) (C : ℝ) (hΦC : ∀ p, |Φ p| ≤ C)
    (Y : Ω → ℝ) (hY : Measurable[M.filtration s] Y)
    (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, Φ (Y ω, fun u => M.B (s + u) ω - M.B s ω) ∂M.P =
      ∫ ω in A, (∫ ω', Φ (Y ω, fun u => M.B u ω') ∂M.P) ∂M.P := by sorry

end PeskirShiryaev.AmericanPut
