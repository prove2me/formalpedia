-- Prove2me | Theorems.hex_79.hex_7d.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_limit
-- name    : PeskirShiryaev.LocalTime.LT.isStochInt_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:43.472651+00:00
-- url     : https://prove2.me/theorems/797dd6ad-2d48-4345-9a79-b0240e66602a
-- title:
--   Stochastic dominated convergence
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $M$ have bracket clock $Q$. Let $H^n$ be integrands with $J^n=\int H^n\,dM$ (in the `IsStochInt` sense), dominated by a common continuous adapted envelope, $|H^n_t(\omega)|\le K_t(\omega)$, and converging pointwise, $H^n_t(\omega)\to H_t(\omega)$. Then there is a process $J$ with continuous paths such that $J=\int H\,dM$ and, for every $t$,
--
--   $$
--   J^n_t\longrightarrow J_t\quad\text{in probability}.
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isStochInt_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} (hMQ : HasBracket P ℱ M Q)
    {H : ℕ → ℝ≥0 → Ω → ℝ} {H' K : ℝ≥0 → Ω → ℝ}
    (hK : ∀ ω, Continuous (fun t => K t ω)) (hKa : Adapted ℱ K)
    (hHK : ∀ n t ω, |H n t ω| ≤ K t ω)
    (hlim : ∀ t ω, Tendsto (fun n => H n t ω) atTop (𝓝 (H' t ω)))
    {J : ℕ → ℝ≥0 → Ω → ℝ} (hJ : ∀ n, IsStochInt P ℱ M Q (H n) (J n)) :
    ∃ J' : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J' t ω)) ∧ IsStochInt P ℱ M Q H' J' ∧
      ∀ t, TendstoInMeasure P (fun n => J n t) atTop (J' t) := by sorry
