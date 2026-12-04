-- Prove2me | Theorems.hex_5c.hex_39.Thm_FractionalTorusHeatTrace_exists_stableSubordinatorMeasure_of_approximants
-- name    : FractionalTorusHeatTrace.exists_stableSubordinatorMeasure_of_approximants
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-02T14:45:00.428051+00:00
-- url     : https://prove2.me/theorems/5c395a95-0171-5e44-aefb-0d8037eecc30
-- title:
--   Existence of the $(\alpha/2)$-stable subordinator measure from Laplace approximants
-- statement:
--   Let $\alpha \in (0, 2)$ and let $(\mu_n)_{n \in \mathbb{N}}$ be a sequence of Borel probability measures on $\mathbb{R}$ satisfying $\mu_n((-\infty, 0)) = 0$ for all $n$, together with the uniform Laplace lower bound
--
--   $$e^{-\lambda^{\alpha/2}} \le \int_{\mathbb{R}} e^{-\lambda u}\,d\mu_n(u) \qquad (\forall n \in \mathbb{N},\ \forall \lambda \ge 0)$$
--
--   and pointwise convergence
--
--   $$\lim_{n \to \infty} \int_{\mathbb{R}} e^{-\lambda u}\,d\mu_n(u) = e^{-\lambda^{\alpha/2}} \qquad (\forall \lambda \ge 0).$$
--
--   Then there exists a Borel probability measure $\nu$ satisfying `IsStableSubordinatorMeasure α ν`, i.e., $\nu((-\infty, 0]) = 0$ and $\int_{\mathbb{R}} e^{-\lambda u}\,d\nu(u) = e^{-\lambda^{\alpha/2}}$ for all $\lambda \ge 0$.
--
--   This decouples weak-compactness/tightness extraction (via Prokhorov's theorem) from the explicit construction of the approximating sequence.
--
--   **Formalization Note** The uniform lower bound at $\lambda = 1/R$ yields uniform tail bounds on $(R, \infty)$ via Markov's inequality, while the limit $\lambda \to \infty$ eliminates any mass at $\{0\}$.
-- source:
--   Bochner 1949, Proc. Natl. Acad. Sci. 35, pp. 368-370 (doi:10.1073/pnas.35.7.368); Billingsley 1999, Convergence of Probability Measures (2nd ed.), Ch. 1, Section 5 (Prokhorov's Theorem)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem exists_stableSubordinatorMeasure_of_approximants
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : ℕ → Measure ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, μ n (Set.Iio 0) = 0)
    (hlb : ∀ n (lam : ℝ), 0 ≤ lam →
      Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n)) 
    (htend : ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
        Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) :
    ∃ ν : Measure ℝ, IsStableSubordinatorMeasure α ν := by sorry

end FractionalTorusHeatTrace
