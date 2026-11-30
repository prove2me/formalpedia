-- Prove2me | Theorems.hex_ae.hex_d7.Thm_PeskirShiryaev_LocalTime_LT_ito_time_indep
-- name    : PeskirShiryaev.LocalTime.LT.ito_time_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:50.751468+00:00
-- url     : https://prove2.me/theorems/aed754cd-802c-42fe-8f78-c954f25bd73c
-- title:
--   Itô formula for $C^2$ functions
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   Let $Z_t=Z_0+N_t+U^1_t-U^2_t$ be a continuous adapted semimartingale as above (bracket clock $R$ of $N$; adapted increasing clocks $U^1,U^2$), and let $f\in C^2(\mathbb R)$ with derivatives $f',f''$. Then there is a continuous process $J=\int f'(Z_s)\,dN_s$ such that almost surely, for all $t$,
--
--   $$
--   f(Z_t)=f(Z_0)+J_t+\int_{(0,t]}f'(Z_s)\,d(U^1-U^2)_s+\frac12\int_{(0,t]}f''(Z_s)\,dR_s .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.ito_time_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Z N : ℝ≥0 → Ω → ℝ} {R U₁ U₂ : IncreasingClock Ω}
    (hZc : ∀ ω, Continuous (fun t => Z t ω)) (hZa : Adapted ℱ Z)
    (hNR : HasBracket P ℱ N R) (hU₁ : Adapted ℱ U₁.value) (hU₂ : Adapted ℱ U₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + N t ω + U₁.value t ω - U₂.value t ω)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ N R (fun s ω => f' (Z s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, f (Z t ω) = f (Z 0 ω) + J t ω +
        (clockIntegral U₁ (fun s w => f' (Z s w)) t ω -
          clockIntegral U₂ (fun s w => f' (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => f'' (Z s w)) t ω := by sorry
