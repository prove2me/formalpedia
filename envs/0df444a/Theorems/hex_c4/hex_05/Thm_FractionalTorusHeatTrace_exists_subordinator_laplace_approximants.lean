-- Prove2me | Theorems.hex_c4.hex_05.Thm_FractionalTorusHeatTrace_exists_subordinator_laplace_approximants
-- name    : FractionalTorusHeatTrace.exists_subordinator_laplace_approximants
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-02T14:44:59.833174+00:00
-- url     : https://prove2.me/theorems/c405c61a-635e-5714-ae1c-8eb46bf83afd
-- title:
--   Compound Poisson Laplace approximants for the $(\alpha/2)$-stable subordinator
-- statement:
--   Let $\alpha \in (0, 2)$. There exists a sequence $(\mu_n)_{n \in \mathbb{N}}$ of Borel probability measures on $\mathbb{R}$ such that:
--
--   1. Each $\mu_n$ is supported on $[0, \infty)$, i.e., $\mu_n((-\infty, 0)) = 0$.
--   2. For every $n \in \mathbb{N}$ and $\lambda \ge 0$, the Laplace transform of $\mu_n$ dominates the $(\alpha/2)$-stable Laplace exponent:
--
--   $$e^{-\lambda^{\alpha/2}} \le \int_{\mathbb{R}} e^{-\lambda u}\,d\mu_n(u).$$
--
--   3. For every $\lambda \ge 0$, the Laplace transforms converge pointwise to $e^{-\lambda^{\alpha/2}}$:
--
--   $$\lim_{n \to \infty} \int_{\mathbb{R}} e^{-\lambda u}\,d\mu_n(u) = e^{-\lambda^{\alpha/2}}.$$
--
--   This supplies an explicit real-analytic approximation sequence (obtained from compound Poisson distributions of truncated Lévy measures) that avoids complex contour inversion and directly feeds into tightness and weak-limit extraction.
--
--   **Formalization Note** Support is stated on $[0, \infty)$ via `μ n (Set.Iio 0) = 0` because compound Poisson approximants naturally carry an atom $e^{-M_n} > 0$ at $0$; elimination of the atom at $0$ happens only in the limit.
-- source:
--   Bochner 1949, Proc. Natl. Acad. Sci. 35, pp. 368-370 (doi:10.1073/pnas.35.7.368); Sato 1999, Levy Processes and Infinitely Divisible Distributions, Ch. 2, Theorem 8.1 and Example 24.12

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem exists_subordinator_laplace_approximants
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ μ : ℕ → Measure ℝ,
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, μ n (Set.Iio 0) = 0) ∧
      (∀ n (lam : ℝ), 0 ≤ lam →
        Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n)) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
          Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) := by sorry

end FractionalTorusHeatTrace
