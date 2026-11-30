-- Prove2me | Theorems.hex_5b.hex_72.Thm_PeskirShiryaev_LocalTime_LT_curve_formula_strong
-- name    : PeskirShiryaev.LocalTime.LT.curve_formula_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:57:10.763163+00:00
-- url     : https://prove2.me/theorems/5b72f740-73ea-4c4d-8ba4-20d2e70c6196
-- title:
--   Local time-space formula for a semimartingale (explicit decomposition)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $X_t=X_0+M_t+V^1_t-V^2_t$ be a continuous adapted semimartingale ($M$ a continuous local martingale with bracket clock $Q$, $V^1,V^2$ adapted increasing clocks), $c$ a continuous curve of locally bounded variation and $F$ a function that is $C^{1,2}$ on each closed side of the curve, with one-sided derivatives $F_t^\pm,F_x^\pm,F_{xx}^\pm$ (structure `SideDerivatives`). Write $\bar F_t=\tfrac12(F_t^++F_t^-)$, $\bar F_x=\tfrac12(F_x^++F_x^-)$ for the averaged derivatives on the curve (one-sided values off it), $F_{xx}^{\rm off}$ for $F_{xx}^\pm$ off the curve ($0$ on it), and $[F_x](t)=F_x^+(t,c(t))-F_x^-(t,c(t))$. Then there are an adapted increasing clock $L$ and a continuous process $J$ such that
--
--   1. $L$ is the symmetric local time of $X$ at $c$: $\frac1{2\varepsilon}\int_{(0,t]}\mathbf 1\{c(s)-\varepsilon<X_s<c(s)+\varepsilon\}\,dQ_s\to L_t$ in probability for every $t$;
--   2. $J=\int\bar F_x(s,X_s)\,dM_s$;
--   3. almost surely $\int_{(0,t]}\mathbf 1\{X_s=c(s)\}\,dQ_s=0$ for all $t$;
--   4. almost surely, for all $t$,
--   $$
--   F(t,X_t)=F(0,X_0)+\int_0^t\bar F_t(s,X_s)\,ds+J_t+\int_{(0,t]}\bar F_x(s,X_s)\,d(V^1-V^2)_s+\frac12\int_{(0,t]}F^{\rm off}_{xx}(s,X_s)\,dQ_s+\frac12\int_{(0,t]}[F_x](s)\mathbf 1\{X_s=c(s)\}\,dL_s .
--   $$
--
--   This is the local time-space formula (3.5.9) of Peskir–Shiryaev, with the semimartingale decomposition kept explicit.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.5, local time-space formula (3.5.9) with (3.5.1)–(3.5.6); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535, Theorem 2.1.

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.curve_formula_strong {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {X M : ℝ≥0 → Ω → ℝ} {Q V₁ V₂ : IncreasingClock Ω}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X)
    (hMQ : HasBracket P ℱ M Q) (hV₁ : Adapted ℱ V₁.value) (hV₂ : Adapted ℱ V₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + V₁.value t ω - V₂.value t ω)
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F : ℝ≥0 → ℝ → ℝ} (D : SideDerivatives c F) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P ℱ X Q c L ∧ (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => D.spaceAverage s (X s ω)) J ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if X s w = c s then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        F t (X t ω) = F 0 (X 0 ω) +
          clockIntegral (timeClock Ω) (fun s w => D.timeAverage s (X s w)) t ω + J t ω +
          (clockIntegral V₁ (fun s w => D.spaceAverage s (X s w)) t ω -
            clockIntegral V₂ (fun s w => D.spaceAverage s (X s w)) t ω) +
          (1 / 2 : ℝ) * clockIntegral Q (fun s w => D.secondOff s (X s w)) t ω +
          (1 / 2 : ℝ) * clockIntegral L (fun s w => D.jumpOn s (X s w)) t ω) := by sorry
