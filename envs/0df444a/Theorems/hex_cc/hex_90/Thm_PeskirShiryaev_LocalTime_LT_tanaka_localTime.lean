-- Prove2me | Theorems.hex_cc.hex_90.Thm_PeskirShiryaev_LocalTime_LT_tanaka_localTime
-- name    : PeskirShiryaev.LocalTime.LT.tanaka_localTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:04.054571+00:00
-- url     : https://prove2.me/theorems/cc909641-5ce7-463f-ba87-468aa768b238
-- title:
--   Tanaka formula with symmetric local time
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $Y_t=Y_0+M_t+W^1_t-W^2_t$ be a continuous adapted semimartingale ($M$ a continuous local martingale with bracket clock $Q$, $W^1,W^2$ adapted increasing clocks). Then there are an adapted increasing clock $\ell$ (the symmetric local time of $Y$ at $0$) and a continuous process $Z=\int\operatorname{sign}(Y_s)\,dM_s$ such that
--
--   1. almost surely, for all $t$,
--   $$
--   |Y_t|=|Y_0|+Z_t+\int_{(0,t]}\operatorname{sign}(Y_s)\,d(W^1-W^2)_s+\ell_t ;
--   $$
--   2. for every $t$, $\displaystyle \frac1{2\varepsilon}\int_{(0,t]}\mathbf 1\{-\varepsilon<Y_s<\varepsilon\}\,dQ_s\to\ell_t$ in probability as $\varepsilon\downarrow0$;
--   3. almost surely $\int_{(0,t]}\mathbf 1\{Y_s=0\}\,dQ_s=0$ for all $t$;
--   4. almost surely $\ell$ only increases on $\{Y=0\}$: $\int_{(0,t]}\mathbf 1\{Y_s\ne0\}\,d\ell_s=0$ for all $t$.
--
--   Here $\operatorname{sign}(0)=0$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.tanaka_localTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Y M : ℝ≥0 → Ω → ℝ} {Q W₁ W₂ : IncreasingClock Ω}
    (hYc : ∀ ω, Continuous (fun t => Y t ω)) (hYa : Adapted ℱ Y)
    (hMQ : HasBracket P ℱ M Q) (hW₁ : Adapted ℱ W₁.value) (hW₂ : Adapted ℱ W₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω + M t ω + W₁.value t ω - W₂.value t ω) :
    ∃ (ℓ : IncreasingClock Ω) (Zs : ℝ≥0 → Ω → ℝ),
      Adapted ℱ ℓ.value ∧ (∀ ω, Continuous (fun t => Zs t ω)) ∧
      IsStochInt P ℱ M Q (fun s ω => Real.sign (Y s ω)) Zs ∧
      (∀ᵐ ω ∂P, ∀ t, |Y t ω| = |Y 0 ω| + Zs t ω +
        (clockIntegral W₁ (fun s w => Real.sign (Y s w)) t ω -
          clockIntegral W₂ (fun s w => Real.sign (Y s w)) t ω) + ℓ.value t ω) ∧
      (∀ t, TendstoInMeasure P
        (fun ε : ℝ => fun ω => (2 * ε)⁻¹ * clockIntegral Q
          (fun s w => if -ε < Y s w ∧ Y s w < ε then 1 else 0) t ω)
        (𝓝[>] (0 : ℝ)) (ℓ.value t)) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral Q (fun s w => if Y s w = 0 then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, clockIntegral ℓ (fun s w => if Y s w = 0 then 0 else 1) t ω = 0) := by sorry
