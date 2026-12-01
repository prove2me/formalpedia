-- Prove2me | Theorems.hex_66.hex_55.Thm_DynPrincipalAgent_HJB_unit_mean_of_dom
-- name    : DynPrincipalAgent.HJB.unit_mean_of_dom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:13:54.919171+00:00
-- url     : https://prove2.me/theorems/6655d38c-fed5-540d-9e7e-87f7213eb5db
-- title:
--   Unit mean of the limit under level-set domination
-- statement:
--   Let $(\Omega,\mathcal F,\mu)$ be a finite measure space and let $Y_1,Y_2,\dots$ and $Z$ be measurable functions $\Omega\to[0,\infty]$ such that $\int Y_n\,d\mu=1$ for all $n$ and $Y_n\to Z$ almost everywhere. Suppose there is a finite constant $L$ such that every $Y_n$ is dominated by $L\,Z$ on its own upper level sets:
--   $$\int_{\{Y_n>c\}} Y_n\,d\mu\;\le\;L\int_{\{Y_n>c\}} Z\,d\mu\qquad\text{for all } n \text{ and all } c\in[0,\infty].$$
--   Then
--   $$\int Z\,d\mu=1 .$$
--
--   In Kazamaki's proof that $\mathcal E(M)$ is uniformly integrable for $M\in\mathrm{BMO}$, the domination comes from the conditional Jensen inequality $\mathcal E(M)_\tau\le e^{\|M\|_{\mathrm{BMO}}^2/2}\,\mathbb E[\mathcal E(M)_T\mid\mathcal F_\tau]$, applied on the $\mathcal F_\tau$-measurable set $\{\mathcal E(M)_\tau>c\}$; the lemma converts this domination into uniform integrability and passes the unit mean to the limit.
--
--   **Formalization Note** Values in $[0,\infty]$, lower Lebesgue integrals.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, Lecture Notes in Math. 1579, Springer 1994, proof of Theorem 2.3 (uniform integrability step); Vitali convergence theorem. Used for the Girsanov step behind Lemma 2.5 of J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DynPrincipalAgent.HJB
theorem unit_mean_of_dom {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) (h1 : ∀ n, ∫⁻ ω, Y n ω ∂μ = 1)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hdom : ∀ n (c : ℝ≥0∞), ∫⁻ ω in {ω | c < Y n ω}, Y n ω ∂μ ≤
      L * ∫⁻ ω in {ω | c < Y n ω}, Z ω ∂μ) :
    ∫⁻ ω, Z ω ∂μ = 1 := by sorry
end DynPrincipalAgent.HJB
