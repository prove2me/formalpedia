-- Prove2me | Theorems.hex_70.hex_91.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_clockScale
-- name    : PeskirShiryaev.LocalTime.LT.clockIntegral_clockScale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:51.718773+00:00
-- url     : https://prove2.me/theorems/70914c32-877c-44db-bfdb-8edff0666dfc
-- title:
--   Integral against a scaled clock
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   For a constant $a\ge0$, an increasing clock $K$, a process $H$, $t\ge0$ and $\omega$,
--
--   $$
--   \int_{(0,t]}H\,d(aK)=a\int_{(0,t]}H\,dK .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clockIntegral_clockScale {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ≥0) (K : IncreasingClock Ω) (H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    clockIntegral (clockScale a K) H t ω = (a : ℝ) * clockIntegral K H t ω := by sorry
