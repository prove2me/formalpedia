-- Prove2me | Theorems.hex_82.hex_e1.Thm_IncentInfoAcq_lemma_9
-- name    : IncentInfoAcq.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.938013+00:00
-- url     : https://prove2.me/theorems/82e180dd-e4ac-5fd3-b21b-9f7586f042cc
-- title:
--   Lemma 9 — $\lambda\mapsto\phi(\cdot;0,\lambda)$ is $C^1$ into $L^1$; differentiation of $\hat E$ under the integral; $E(\lambda;t)\to0$ as $\lambda\to0$
-- statement:
--   The map $\lambda \mapsto \phi(\cdot; 0, \lambda)$ is continuously differentiable as an $L^1(\mathbb R)$-valued map on $(0,\infty)$, with $\partial\phi(x;0,\lambda)/\partial\lambda = \varphi(\lambda x) + \lambda x\varphi'(\lambda x)$. Consequently, for every bounded measurable transfer $t$, $\partial\hat E(\lambda;t)/\partial\lambda = \int t(x)\,\partial\phi(x;0,\lambda)/\partial\lambda\,dx$. For every admissible transfer rule, $E(\lambda;t) \to 0$ as $\lambda \to 0$.
--
--   Differences from the source:
--   - encoding: λ ↦ φ(·; 0, λ) continuously differentiable as an L¹(ℝ)-valued map → the pointwise derivative, integrability of g_λ = ϕ(λ·) + λ·ϕ′(λ·), L¹ convergence of difference quotients to g_λ and L¹ continuity of λ ↦ g_λ, in eLpNorm · 1 (values in [0, ∞]); reason: the definition of C¹ into L¹ without forming Lp elements; eLpNorm cannot hide non-integrability
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 9, Appendix D, p. 57; proof pp. 57–58

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

namespace IncentInfoAcq

/-- **Lemma 9** (arXiv:2410.13978v5, Appendix D, p. 57; proof pp. 57–58). The map
`λ ↦ φ(·; 0, λ)` is continuously differentiable as an `L¹(ℝ)`-valued map on `(0, +∞)`, with
`∂φ(x; 0, λ)/∂λ = ϕ(λx) + λxϕ′(λx)`. Consequently, for every bounded measurable transfer `t`,
`∂Ê(λ; t)/∂λ = ∫ t(x) ∂φ(x; 0, λ)/∂λ dx`. For every admissible transfer rule, `E(λ; t) → 0` as
`λ → 0`.

**Formalization Note** `L¹` differentiability is stated without `Lp` elements: the derivative
`g_λ(x) = ϕ(λx) + λxϕ′(λx)` is integrable, the difference quotients converge to it in the `L¹`
seminorm (`eLpNorm · 1`, valued in `[0, ∞]`), and `λ ↦ g_λ` is `L¹`-continuous; the pointwise
derivative is stated as well. -/
theorem lemma_9 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∀ lam : ℝ, 0 < lam →
      (∀ x, HasDerivAt (fun μ => sigDens ϕ x 0 μ) (ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) lam) ∧
      MeasureTheory.Integrable (fun x => ϕ (lam * x) + lam * x * deriv ϕ (lam * x)) ∧
      Filter.Tendsto
        (fun h => MeasureTheory.eLpNorm
          (fun x => (sigDens ϕ x 0 (lam + h) - sigDens ϕ x 0 lam) / h -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      Filter.Tendsto
        (fun μ => MeasureTheory.eLpNorm
          (fun x => (ϕ (μ * x) + μ * x * deriv ϕ (μ * x)) -
            (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) 1 MeasureTheory.volume)
        (nhds lam) (nhds 0)) ∧
    (∀ t : ℝ → ℝ, Measurable t → (∃ M, ∀ x, |t x| ≤ M) → ∀ lam : ℝ, 0 < lam →
      HasDerivAt (fun μ => Ehat ϕ μ t)
        (∫ x, t x * (ϕ (lam * x) + lam * x * deriv ϕ (lam * x))) lam) ∧
    (∀ t : ℝ → ℝ, IsAdmissible t →
      Filter.Tendsto (fun lam => E ϕ lam t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by sorry

end IncentInfoAcq
