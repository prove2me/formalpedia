-- Prove2me | Theorems.hex_6e.hex_6d.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_assoc
-- name    : PeskirShiryaev.LocalTime.LT.isStochInt_assoc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:25.202198+00:00
-- url     : https://prove2.me/theorems/6e6df425-028e-581a-a1ce-24eac488c04f
-- title:
--   Associativity of the stochastic integral
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $N'=\int G\,dM$ with $|G|\le1$, so that $N'$ has bracket clock $\int G^2dQ$, and let $J=\int H\,dN'$ where $H$ is bounded by a continuous adapted envelope. Then
--
--   $$
--   J=\int HG\,dM .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isStochInt_assoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {G N' H J K : ℝ≥0 → Ω → ℝ}
    (hG : IsStochInt P ℱ M Q G N') (hGb : ∀ t ω, |G t ω| ≤ 1)
    (hH : IsStochInt P ℱ N' (intClock Q (fun s ω => G s ω ^ 2)) H J)
    (hHK : LocBddBy ℱ H K) :
    IsStochInt P ℱ M Q (fun t ω => H t ω * G t ω) J := by sorry
