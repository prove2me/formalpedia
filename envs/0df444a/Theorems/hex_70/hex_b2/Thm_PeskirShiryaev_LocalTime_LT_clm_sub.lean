-- Prove2me | Theorems.hex_70.hex_b2.Thm_PeskirShiryaev_LocalTime_LT_clm_sub
-- name    : PeskirShiryaev.LocalTime.LT.clm_sub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:52.217817+00:00
-- url     : https://prove2.me/theorems/70b2e42f-a9b9-4c0d-b079-3246c93f12e4
-- title:
--   Difference of continuous local martingales
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. A *continuous local martingale* is an adapted process, a.s. continuous and a.s. zero at time $0$, which is localised to martingales by a sequence of stopping times. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$.
--
--   If $M$ and $N$ are continuous local martingales, then so is $M-N$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clm_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M N : ℝ≥0 → Ω → ℝ} (hM : ContinuousLocalMartingale P ℱ M)
    (hN : ContinuousLocalMartingale P ℱ N) :
    ContinuousLocalMartingale P ℱ (fun t ω => M t ω - N t ω) := by sorry
