-- Prove2me | Theorems.hex_ca.hex_ad.Thm_PeskirShiryaev_LocalTime_LT_tendstoInMeasure_wsum
-- name    : PeskirShiryaev.LocalTime.LT.tendstoInMeasure_wsum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:32.691282+00:00
-- url     : https://prove2.me/theorems/caadb17d-2208-57e6-8a63-7d87dccb0f2e
-- title:
--   Weighted quadratic variation
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Let $N$ be a continuous local martingale with bracket clock $R$ ($N^2-R$ a continuous local martingale) and let $g$ be adapted with continuous paths. Then for every $t\ge0$, along the dyadic partitions $t^n_k=\min(k2^{-n},t)$,
--
--   $$
--   \sum_{k<\lceil 2^nt\rceil}g_{t^n_k}\big(N_{t^n_{k+1}}-N_{t^n_k}\big)^2\longrightarrow\int_{(0,t]}g_s\,dR_s\quad\text{in probability}.
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.tendstoInMeasure_wsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {N : ℝ≥0 → Ω → ℝ} {R : IncreasingClock Ω} (hNR : HasBracket P ℱ N R)
    {g : ℝ≥0 → Ω → ℝ} (hgc : ∀ ω, Continuous (fun t => g t ω)) (hga : Adapted ℱ g)
    (t : ℝ≥0) :
    TendstoInMeasure P (fun n => wsum n g N t) atTop (clockIntegral R g t) := by sorry
