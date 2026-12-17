-- Prove2me | Theorems.hex_cb.hex_50.Thm_SwitchbackFLD_conditional_average_cutoff_profile
-- name    : SwitchbackFLD.conditional_average_cutoff_profile
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:00.049874+00:00
-- url     : https://prove2.me/theorems/cb5084db-2d6f-5645-aed4-6051d5d89b16
-- title:
--   Time-averaged conditional demand at patience-dependent prices
-- statement:
--   Under Assumptions 1 and 4 there are a reference probability $\nu$ on $[0,\Gamma]$ and weighted conditional average demands $F_\gamma$. Almost everywhere these curves are twice differentiable, bounded by $H$ in absolute value, and have $|F_\gamma^{\prime\prime}|\le H\rho$ on the regularity interval. For every measurable nonnegative cutoff $z$ taking values inside this interval on $[0,\Gamma]$,
--   $$
--   \lim_{T\to\infty}T^{-1}\sum_{t=1}^T A_t(z)=\int F_\gamma(z(\gamma))\,d\nu(\gamma).
--   $$
--
--   This represents the time-average benchmark for a general population by curves with a common curvature bound.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.1, pp. 40–41, proof of Theorem 4 using (8)–(9) of Assumption 4, p. 12.

import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
open SwitchbackFLD MeasureTheory Filter Topology Set

theorem SwitchbackFLD.conditional_average_cutoff_profile (V Γ d0 ρ r H p : ℝ) (P : Population) (hP : IsModel V P) (hΓ : Assumption1 Γ P)
    (h4 : Assumption4 p Γ H d0 ρ r P) :
    ∃ (ν : Measure ℝ) (F : ℝ → ℝ → ℝ), IsProbabilityMeasure ν ∧
      (∀ᵐ g ∂ν, g ∈ Icc 0 Γ ∧ Differentiable ℝ (F g) ∧ Differentiable ℝ (deriv (F g)) ∧
        (∀ x, |F g x| ≤ H) ∧ ∀ x ∈ Ioo (p-r) (p+r), |deriv (deriv (F g)) x| ≤ H*ρ) ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ g ∈ Icc 0 Γ, 0 ≤ z g ∧ z g ∈ Ioo (p-r) (p+r)) →
        AEStronglyMeasurable (fun g => F g (z g)) ν ∧
        Tendsto (cesaro fun t => cutoffDemand P t z) atTop (𝓝 (∫ g, F g (z g) ∂ν)) := by sorry
