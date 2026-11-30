-- Prove2me | Theorems.hex_68.hex_2c.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_rsum
-- name    : PeskirShiryaev.LocalTime.LT.isStochInt_rsum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:17.61428+00:00
-- url     : https://prove2.me/theorems/682cffca-b87e-5242-95bd-f5eb14ba907f
-- title:
--   Stochastic integrals of dyadic step integrands are Riemann sums
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $M$ be a continuous local martingale with bracket clock $Q$ (i.e. $M^2-Q$ is a continuous local martingale), and let $H$ be adapted with continuous paths. For $n\in\mathbb N$ let $\lfloor s\rfloor_n$ be the left dyadic point of $s$. Then
--
--   $$
--   \int_0^t H_{\lfloor s\rfloor_n}\,dM_s=\sum_{k<\lceil2^nt\rceil}H_{t^n_k}\big(M_{t^n_{k+1}}-M_{t^n_k}\big),\qquad t^n_k=\min(k2^{-n},t),
--   $$
--
--   in the sense that the Riemann-sum process is an `IsStochInt` integral of the step integrand.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isStochInt_rsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} (hMQ : HasBracket P ℱ M Q)
    {H : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω)) (hHa : Adapted ℱ H) (n : ℕ) :
    IsStochInt P ℱ M Q (fun t ω => H (dyLeft n t) ω) (rsum n H M) := by sorry
