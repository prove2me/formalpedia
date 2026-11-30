-- Prove2me | Theorems.hex_7a.hex_9c.Thm_PeskirShiryaev_LocalTime_LT_hasBracket_of_isStochInt
-- name    : PeskirShiryaev.LocalTime.LT.hasBracket_of_isStochInt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:49.868317+00:00
-- url     : https://prove2.me/theorems/7a9c5c67-4171-4d11-b107-48d92d6bc24b
-- title:
--   Bracket of a stochastic integral
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   If $J=\int G\,dM$, then $J$ is a continuous local martingale with bracket clock $\int G^2\,dQ$:
--
--   $$
--   \langle J\rangle_t=\int_{(0,t]}G_s^2\,dQ_s .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.hasBracket_of_isStochInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {G J : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochInt P ℱ M Q G J) :
    HasBracket P ℱ J (intClock Q (fun s ω => G s ω ^ 2)) := by sorry
