-- Prove2me | Theorems.hex_d0.hex_bb.Thm_FractionalTorusHeatTrace_eq_of_laplace_eq_of_supported_pos
-- name    : FractionalTorusHeatTrace.eq_of_laplace_eq_of_supported_pos
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-02T14:45:00.116154+00:00
-- url     : https://prove2.me/theorems/d0bb247c-e15b-5320-96e4-418730ebac63
-- title:
--   Uniqueness of positive-supported probability measures via Laplace transforms
-- statement:
--   Let $\mu_1$ and $\mu_2$ be Borel probability measures on $\mathbb{R}$ supported strictly on $(0, \infty)$, i.e., $\mu_1((-\infty, 0]) = \mu_2((-\infty, 0]) = 0$. Suppose their Laplace transforms agree on $[0, \infty)$:
--
--   $$\int_{\mathbb{R}} e^{-\lambda u}\,d\mu_1(u) = \int_{\mathbb{R}} e^{-\lambda u}\,d\mu_2(u) \qquad (\forall \lambda \ge 0).$$
--
--   Then $\mu_1 = \mu_2$ as measures on $\mathbb{R}$.
--
--   This is the classical uniqueness theorem for Laplace transforms of probability distributions on $(0, \infty)$, completely independent of the stability index $\alpha$ and broadly reusable across probability and harmonic analysis.
--
--   **Formalization Note** Both measures are typed as `MeasureTheory.Measure ℝ` with `[IsProbabilityMeasure μᵢ]` and `μᵢ (Set.Iic 0) = 0` rather than measures restricted to the subtype `(0, ∞)`.
-- source:
--   Feller 1971, An Introduction to Probability Theory and Its Applications, Vol. II (2nd ed.), Ch. XIII.1, Theorem 1a (pp. 430-431); Pollard 1946, Bull. Amer. Math. Soc. 52, pp. 908-910 (doi:10.1090/S0002-9904-1946-08672-3)

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem eq_of_laplace_eq_of_supported_pos
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂) :
    μ₁ = μ₂ := by sorry

end FractionalTorusHeatTrace
