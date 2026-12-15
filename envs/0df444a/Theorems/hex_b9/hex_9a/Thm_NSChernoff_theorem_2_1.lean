-- Prove2me | Theorems.hex_b9.hex_9a.Thm_NSChernoff_theorem_2_1
-- name    : NSChernoff.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:50.890157+00:00
-- url     : https://prove2.me/theorems/b99ab048-7869-54e5-9f23-85b66892a48d
-- title:
--   Theorem 2.1 — classical Chernoff bound on an arbitrary measurable space: lim n⁻¹ log Δ(P0^n, P1^n) = inf_{0≤s≤1} log ∫p1^s p0^{1−s}dμ
-- statement:
--   Let $P_0,P_1$ be two probability measures on an arbitrary measurable space $(\Omega,\Sigma)$ (supports possibly different), $\mu=P_0+P_1$ and $p_i=dP_i/d\mu$. For the product measures $P_0^n,P_1^n$ of $n$ i.i.d. observations, the limit below exists and
--   $$\lim_{n\to\infty}n^{-1}\log\Delta(P_0^n,P_1^n)=\inf_{0\le s\le1}\log\int p_1^sp_0^{1-s}\,d\mu,$$
--   where $\Delta$ is the minimal Bayesian error (6) with equal weights.
--
--   Differences from the source:
--   - encoding: log of an error probability that may vanish; liminf / lim / inf of such logs → EReal-valued logarithm (ENNReal.log, log 0 = −∞), (1/n)·log computed in EReal, liminf/limit/infimum in EReal; reason: the errors vanish when the hypotheses are orthogonal or mutually singular, and the source's bound is then log 0 = −∞; EReal keeps those cases with their intended values; same instances
--   - encoding: Err(λ) = ½(E_{P0} λ + E_{P1}(1 − λ)) and Δ = inf over test functions 0 ≤ λ ≤ 1 → testErr with lower Lebesgue integrals of ENNReal.ofReal of the integrand, bayesErr = ⨅ over measurable φ : Ω → ℝ with 0 ≤ φ ≤ 1, valued in [0, ∞]; reason: test functions are measurable [0,1]-valued (p. 1); the lintegral of a [0,1]-valued function is its expectation; same values
--   - encoding: p_i = dP_i/dμ, μ = P0 + P1, A(s) = ∫ p1^s p0^{1−s} dμ → p_i = P_i.rnDeriv (P0 + P1) (ENNReal-valued), A(s) = ∫⁻ p1^s · p0^{1−s} d(P0 + P1) with ENNReal powers (0^0 = 1); reason: the Radon–Nikodym derivative is the paper's density; 0^0 = 1 gives A(0) = A(1) = 1 exactly as on p. 11; same values
--   - encoding: product measure P^n of n i.i.d. observations on Ω^n → Measure.pi (fun _ : Fin n => P) on Fin n → Ω; reason: Lean's product measure; same instances
-- source:
--   arXiv:quant-ph/0607216v2, Theorem 2.1

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory Filter Topology
open scoped ENNReal

/-!
Theorem 2.1 of M. Nussbaum and A. Szkoła, arXiv:quant-ph/0607216v2, p. 7: the classical Chernoff
bound for two arbitrary probability measures on an arbitrary measurable space (supports possibly
different). The limit exists and equals `inf_{0 ≤ s ≤ 1} log ∫ p1^s p0^{1−s} dμ`, `μ = P0 + P1`,
in `EReal` (`log 0 = −∞`).
-/

namespace NSChernoff

/-- Theorem 2.1: `lim_{n → ∞} n⁻¹ log Δ(P0^n, P1^n) = inf_{0 ≤ s ≤ 1} log ∫ p1^s p0^{1−s} dμ`, where
`p_i = dP_i/dμ` and `μ = P0 + P1`. -/
theorem theorem_2_1 {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] :
    Tendsto (fun n : ℕ => normLog n (bayesErr (prodMeasure P0 n) (prodMeasure P1 n))) atTop
      (𝓝 (chernoffExponent P0 P1)) := by sorry

end NSChernoff
