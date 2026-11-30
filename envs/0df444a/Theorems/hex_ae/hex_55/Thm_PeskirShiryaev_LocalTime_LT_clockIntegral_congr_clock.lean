-- Prove2me | Theorems.hex_ae.hex_55.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_congr_clock
-- name    : PeskirShiryaev.LocalTime.LT.clockIntegral_congr_clock
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:55.035911+00:00
-- url     : https://prove2.me/theorems/ae550049-0bbc-5f0d-ac3f-addd235908fb
-- title:
--   Clocks with equal values have equal integrals
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Let $K_1,K_2$ be increasing clocks and $\omega$ a sample point with $K_1(t,\omega)=K_2(t,\omega)$ for all $t\ge0$. Then for every process $H$ and $t\ge0$,
--
--   $$
--   \int_{(0,t]}H\,dK_1(\omega)=\int_{(0,t]}H\,dK_2(\omega),
--   $$
--
--   and $H(\omega)$ is integrable on $(0,t]$ against $dK_1(\omega)$ if and only if it is against $dK_2(\omega)$.
--
--   This lets one replace a clock by an indistinguishable one, e.g. a quadratic variation by its explicit density representation.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clockIntegral_congr_clock {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ : IncreasingClock Ω} {ω : Ω}
    (h : ∀ t, K₁.value t ω = K₂.value t ω) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    clockIntegral K₁ H t ω = clockIntegral K₂ H t ω ∧
      (IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure ↔
        IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure) := by sorry
