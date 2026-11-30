-- Prove2me | Theorems.hex_5a.hex_ae.Thm_PeskirShiryaev_AmericanPut_optional_sampling_closed
-- name    : PeskirShiryaev.AmericanPut.optional_sampling_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:41.364719+00:00
-- url     : https://prove2.me/theorems/5aae0f0b-8e51-4884-a609-24ab77cfccee
-- title:
--   Optional sampling for continuous closed martingales at optional times
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). A random time $\tau\ge0$ is called *optional* when $\{\tau<s\}\in\mathcal F_s$ for every $s\ge0$; every stopping time is optional. Let $(Y_s)_{0\le s\le T_0}$ be a real process with continuous paths on $[0,T_0]$, with $Y_s$ integrable and $\mathcal F_s$-measurable, and closed by $Y_{T_0}$ in the sense that $\int_A Y_s\,dP=\int_A Y_{T_0}\,dP$ for all $A\in\mathcal F_s$, $s\le T_0$. Then for every optional time $\tau\le T_0$,
--
--   $$E[Y_\tau]=E[Y_{T_0}].$$
--
--   This is the optional sampling theorem used in Section 25.2 (p. 60 of the source), stated for optional rather than stopping times because first exit times from open sets are only optional for the natural filtration.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, optional sampling theorem p. 60, used in Section 25.2 eqs. (25.2.58), (25.2.61), (25.2.65)-(25.2.69)

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem optional_sampling_closed {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0))
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s))
    (hint : ∀ s, s ≤ T0 → Integrable (Y s) M.P)
    (hmart : ∀ s, s ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s ω ∂M.P = ∫ ω in A, Y T0 ω ∂M.P)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Y (τ ω) ω ∂M.P = ∫ ω, Y T0 ω ∂M.P := by sorry

end PeskirShiryaev.AmericanPut
