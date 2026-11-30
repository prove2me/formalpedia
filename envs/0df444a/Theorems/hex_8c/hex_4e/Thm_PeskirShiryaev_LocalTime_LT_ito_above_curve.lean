-- Prove2me | Theorems.hex_8c.hex_4e.Thm_PeskirShiryaev_LocalTime_LT_ito_above_curve
-- name    : PeskirShiryaev.LocalTime.LT.ito_above_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:39.019639+00:00
-- url     : https://prove2.me/theorems/8c4ebf1f-643e-5c06-9617-457e2c5d4624
-- title:
--   Itô formula on the closed region above a curve
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $Z$ be a continuous adapted process with decomposition $Z_t=Z_0+N_t+U^1_t-U^2_t$ a.s., where $N$ is a continuous local martingale with bracket clock $R$ and $U^1,U^2$ are adapted increasing clocks. Let $F,F_t,F_x,F_{xx}$ be jointly continuous on $\mathbb R_{\ge0}\times\mathbb R$ and suppose that almost surely there is a continuous curve $c$ of locally bounded variation with $Z_t\ge c(t)$ for all $t$, such that $F_t,F_x,F_{xx}$ are the time derivative and first and second space derivatives of $F$ strictly above $c$. Then there is a continuous process $J=\int F_x(s,Z_s)\,dN_s$ such that almost surely, for all $t$,
--
--   $$
--   F(t,Z_t)=F(0,Z_0)+\int_0^tF_t(s,Z_s)\,ds+J_t+\int_{(0,t]}F_x(s,Z_s)\,d(U^1-U^2)_s+\frac12\int_{(0,t]}F_{xx}(s,Z_s)\,dR_s .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.ito_above_curve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Z N : ℝ≥0 → Ω → ℝ} {R U₁ U₂ : IncreasingClock Ω}
    (hZc : ∀ ω, Continuous (fun t => Z t ω)) (hZa : Adapted ℱ Z)
    (hNR : HasBracket P ℱ N R) (hU₁ : Adapted ℱ U₁.value) (hU₂ : Adapted ℱ U₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + N t ω + U₁.value t ω - U₂.value t ω)
    {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : ∀ᵐ ω ∂P, ∃ c : ℝ≥0 → ℝ, RegularCurve c ∧ C12Above c F Ft Fx Fxx ∧
      ∀ t, c t ≤ Z t ω) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ N R (fun s ω => Fx s (Z s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, F t (Z t ω) = F 0 (Z 0 ω) +
        clockIntegral (timeClock Ω) (fun s w => Ft s (Z s w)) t ω + J t ω +
        (clockIntegral U₁ (fun s w => Fx s (Z s w)) t ω -
          clockIntegral U₂ (fun s w => Fx s (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => Fxx s (Z s w)) t ω := by sorry
