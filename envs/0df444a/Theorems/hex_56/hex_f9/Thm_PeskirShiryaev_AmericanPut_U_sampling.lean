-- Prove2me | Theorems.hex_56.hex_f9.Thm_PeskirShiryaev_AmericanPut_U_sampling
-- name    : PeskirShiryaev.AmericanPut.U_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:21.175606+00:00
-- url     : https://prove2.me/theorems/56f9eb54-ed5c-57ec-bdce-e22de8164332
-- title:
--   Martingale property of the premium process (25.2.71) at optional times
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). A random time $\tau\ge0$ is called *optional* when $\{\tau<s\}\in\mathcal F_s$ for every $s\ge0$; every stopping time is optional. Let $c$ be measurable and continuous outside a countable set, $t\in[0,T]$, $x>0$, and let $\tau\le T-t$ be optional. Then
--
--   $$U^c(t,x)=E\Big[e^{-r\tau}U^c(t+\tau,X^x_\tau)+rK\int_0^\tau e^{-ru}\mathbf 1\{X^x_u\le c(t+u)\}\,du\Big].$$
--
--   This is optional sampling for the martingale (25.2.71) of Remark 25.4, whose martingale property follows from the Markov property alone.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, Remark 25.4, (25.2.71), p. 392; also (25.2.55)

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem U_sampling {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ)
    (hc : Measurable c) (hcc : Set.Countable {s | ¬ ContinuousAt c s})
    (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ (M.T - t).toNNReal)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    M.U c t x = ∫ ω, (Real.exp (-M.r * τ ω) * M.U c (t + τ ω) (M.stock x (τ ω) ω) +
      M.r * M.K * ∫ u in (0 : ℝ)..(τ ω : ℝ), Real.exp (-M.r * u) *
        Set.indicator {v : ℝ | M.stock x v.toNNReal ω ≤ c (t + v)} (fun _ => (1 : ℝ)) u) ∂M.P := by sorry

end PeskirShiryaev.AmericanPut
