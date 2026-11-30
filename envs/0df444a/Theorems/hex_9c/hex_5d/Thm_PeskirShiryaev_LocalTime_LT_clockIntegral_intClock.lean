-- Prove2me | Theorems.hex_9c.hex_5d.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_intClock
-- name    : PeskirShiryaev.LocalTime.LT.clockIntegral_intClock
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:47.962556+00:00
-- url     : https://prove2.me/theorems/9c5d7cd8-229d-47bb-bed2-2bafa07cae41
-- title:
--   Integration against an integral clock
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Let $K$ be an increasing clock, $h\ge0$ and $H$ processes, and fix $\omega$ such that $s\mapsto h_s(\omega)$ is measurable and locally $dK(\omega)$-integrable and $s\mapsto H_s(\omega)$ is measurable. Then for every $t\ge0$
--
--   $$
--   \int_{(0,t]}H_s(\omega)\,d\Big(\textstyle\int h\,dK\Big)_s(\omega)=\int_{(0,t]}h_s(\omega)H_s(\omega)\,dK_s(\omega).
--   $$
--
--   This is the chain rule $d(\int h\,dK)=h\,dK$ for Lebesgue–Stieltjes measures.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clockIntegral_intClock {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {h H : ℝ≥0 → Ω → ℝ}
    (hnn : ∀ t ω, 0 ≤ h t ω) {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure)
    (hhm : Measurable (fun s : ℝ => h s.toNNReal ω))
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (t : ℝ≥0) :
    clockIntegral (intClock K h) H t ω = clockIntegral K (fun s w => h s w * H s w) t ω := by sorry
