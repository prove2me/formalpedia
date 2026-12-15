-- Prove2me | Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7
-- name    : NSChernoff.eq_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:43.693564+00:00
-- url     : https://prove2.me/theorems/6f51ea38-bbbd-5ae3-96a6-5674c3628df2
-- title:
--   Eq. (7) — the maximum-likelihood test is optimal: Δ(P0,P1) = Err(λ*) = ½∫min(p0,p1)dμ
-- statement:
--   Let $P_0,P_1$ be probability measures on an arbitrary measurable space $(\Omega,\Sigma)$, $\mu$ a dominating measure and $p_0,p_1$ measurable densities, $P_i=p_i\cdot\mu$. Let $\lambda^*=\mathbf 1\{p_1-p_0>0\}$. Then
--   $$\Delta(P_0,P_1)=\mathrm{Err}(\lambda^*)\quad\text{and}\quad\mathrm{Err}(\lambda^*)=\tfrac12\int\min(p_0,p_1)\,d\mu.$$
--
--   Differences from the source:
--   - encoding: Err(λ) = ½(E_{P0} λ + E_{P1}(1 − λ)) and Δ = inf over test functions 0 ≤ λ ≤ 1 → testErr with lower Lebesgue integrals of ENNReal.ofReal of the integrand, bayesErr = ⨅ over measurable φ : Ω → ℝ with 0 ≤ φ ≤ 1, valued in [0, ∞]; reason: test functions are measurable [0,1]-valued (p. 1); the lintegral of a [0,1]-valued function is its expectation; same values
--   - encoding: densities p0, p1 for some dominating measure μ → any measure μ and measurable p0, p1 : Ω → [0,∞] with P_i = μ.withDensity p_i; reason: this is the definition of a density w.r.t. a dominating measure; same instances
--   - encoding: Δ(P0,P1) = Err(λ*) = ½ ∫ min(p0,p1) dμ (a chain) → conjunction of the two equalities; reason: same content
-- source:
--   arXiv:quant-ph/0607216v2, Eq. (7) (Section 2, p. 7)

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory
open scoped ENNReal

/-!
Eq. (7) of M. Nussbaum and A. Szkoła, arXiv:quant-ph/0607216v2, Section 2, p. 7: the
maximum-likelihood test `λ* = 1{p1 − p0 > 0}` attains the minimal Bayesian error, and
`Δ(P0, P1) = Err(λ*) = ½ ∫ min(p0, p1) dμ`, for densities `p0, p1` of `P0, P1` with respect to any
dominating measure `μ`.
-/

namespace NSChernoff

/-- Eq. (7): for probability measures `P0, P1` on an arbitrary measurable space with densities
`p0, p1` with respect to some dominating measure `μ` (`P_i = p_i · μ`),
`Δ(P0, P1) = Err(λ*)` and `Err(λ*) = ½ ∫ min(p0, p1) dμ`, where `λ* = 1{p1 > p0}`. -/
theorem eq_7 {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (μ : Measure Ω) (p0 p1 : Ω → ℝ≥0∞) (hp0 : Measurable p0) (hp1 : Measurable p1)
    (hP0 : P0 = μ.withDensity p0) (hP1 : P1 = μ.withDensity p1) :
    bayesErr P0 P1 = testErr P0 P1 (mlTestOf p0 p1) ∧
      testErr P0 P1 (mlTestOf p0 p1) = 2⁻¹ * ∫⁻ ω, min (p0 ω) (p1 ω) ∂μ := by sorry

end NSChernoff
