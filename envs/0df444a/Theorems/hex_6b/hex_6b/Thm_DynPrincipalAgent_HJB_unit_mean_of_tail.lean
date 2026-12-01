-- Prove2me | Theorems.hex_6b.hex_6b.Thm_DynPrincipalAgent_HJB_unit_mean_of_tail
-- name    : DynPrincipalAgent.HJB.unit_mean_of_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:13:54.678869+00:00
-- url     : https://prove2.me/theorems/6b6b7b95-92bc-52c6-aa26-c65e10264d04
-- title:
--   Unit mean passes to a.e. limits under uniform tail bounds
-- statement:
--   Let $(\Omega,\mathcal F,\mu)$ be a finite measure space and let $Y_1,Y_2,\dots$ and $Z$ be measurable functions $\Omega\to[0,\infty]$. Assume
--
--   1. $\int Y_n\,d\mu = 1$ for every $n$;
--   2. $Y_n\to Z$ $\mu$-almost everywhere;
--   3. the tails are uniformly small: for every $\varepsilon>0$ there is a finite level $c$ with
--   $$\sup_n \int (Y_n-c)^+\,d\mu\le\varepsilon .$$
--
--   Then
--   $$\int Z\,d\mu = 1 .$$
--
--   This is the form of Vitali's convergence theorem used in the proof that the stochastic exponential of a BMO martingale is a uniformly integrable martingale (Kazamaki's theorem): one exhibits localized exponentials $Y_n=\mathcal E(M)_{\sigma_n}$ with unit mean, converging to $\mathcal E(M)_T$, whose tails are controlled uniformly.
--
--   **Formalization Note** The functions take values in $[0,\infty]$ and integrals are lower Lebesgue integrals; $(Y_n-c)^+$ is the truncated subtraction `Y n ω - c` in `ℝ≥0∞`.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, Lecture Notes in Math. 1579, Springer 1994, proof of Theorem 2.3 (uniform integrability step); Vitali convergence theorem. Used for the Girsanov step behind Lemma 2.5 of J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DynPrincipalAgent.HJB
theorem unit_mean_of_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ n, ∫⁻ ω, (Y n ω - c) ∂μ ≤ ε) :
    ∫⁻ ω, Z ω ∂μ = 1 := by sorry
end DynPrincipalAgent.HJB
