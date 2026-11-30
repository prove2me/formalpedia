-- Prove2me | Theorems.hex_4e.hex_10.Thm_PeskirShiryaev_LocalTime_LT_clm_const_mul
-- name    : PeskirShiryaev.LocalTime.LT.clm_const_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:17.52435+00:00
-- url     : https://prove2.me/theorems/4e1059db-d363-5227-8809-eb02e27b84ec
-- title:
--   Scalar multiples of continuous local martingales
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. A *continuous local martingale* is an adapted process, a.s. continuous and a.s. zero at time $0$, which is localised to martingales by a sequence of stopping times.
--
--   If $M$ is a continuous local martingale and $a\in\mathbb R$, then $aM$ is a continuous local martingale.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clm_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (hM : ContinuousLocalMartingale P ℱ M) (a : ℝ) :
    ContinuousLocalMartingale P ℱ (fun t ω => a * M t ω) := by sorry
