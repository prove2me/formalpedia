-- Prove2me | Theorems.hex_52.hex_99.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_clockAdd_iff
-- name    : PeskirShiryaev.LocalTime.LT.integrableOn_clockAdd_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:50.565258+00:00
-- url     : https://prove2.me/theorems/52993be0-267f-4485-8f08-f448718e125c
-- title:
--   Integrability against a sum of clocks
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   For increasing clocks $K_1,K_2$, a process $H$, $\omega$ and $t\ge0$: $H(\omega)$ is integrable on $(0,t]$ with respect to $d(K_1+K_2)(\omega)$ if and only if it is integrable there with respect to both $dK_1(\omega)$ and $dK_2(\omega)$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.integrableOn_clockAdd_iff {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0} :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) ((clockAdd K₁ K₂).path ω).measure
      ↔ IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure ∧
        IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure := by sorry
