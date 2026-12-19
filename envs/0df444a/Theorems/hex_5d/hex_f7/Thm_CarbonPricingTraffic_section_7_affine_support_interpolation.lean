-- Prove2me | Theorems.hex_5d.hex_f7.Thm_CarbonPricingTraffic_section_7_affine_support_interpolation
-- name    : CarbonPricingTraffic.section_7_affine_support_interpolation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:32:34.999991+00:00
-- url     : https://prove2.me/theorems/5df7c49b-73e0-50dc-b7ef-9aeb41a1a71f
-- title:
--   Affine travel times: equilibria with a common tight support interpolate affinely in the price
-- statement:
--   The algorithms of Section 5 compute the whole equilibrium curve $\lambda\mapsto x(\lambda)$ for separable, piecewise-affine, strictly increasing travel times. They rely on the fact that the curve is affine on every price interval on which the *active support* (eqs. (12)–(13)) stays fixed. Section 7 asks to extend these algorithms beyond separable piecewise-affine travel times. This theorem isolates the structural fact behind the affine pieces and proves it for arbitrary affine travel times, which may be non-separable and asymmetric.
--
--   Consider a routing game with commodities $i$, path sets $\mathcal P_i$ and affine path travel times
--
--   $$
--   \tau_p(x)=\sum_q A_{p,q}\,x_q+b_p ,
--   $$
--
--   with arbitrary real matrix $A$ and vector $b$, and constant externality factors $g_p$. The priced cost at price $\lambda$ is $c^\lambda_p(x)=\tau_p(x)+\lambda g_p$. Let $x^1,x^2$ be feasible flows and $\lambda_1,\lambda_2$ prices with a *common tight support*: every path $p$ used by $x^1$ or by $x^2$ is a cheapest path of its commodity both for $c^{\lambda_1}(x^1)$ and for $c^{\lambda_2}(x^2)$. Then for every $\mu\in[0,1]$:
--
--   1. the flow $\mu x^1+(1-\mu)x^2$ is a Wardrop equilibrium at the price $\mu\lambda_1+(1-\mu)\lambda_2$;
--   2. its total externality is the same convex combination:
--
--   $$
--   G\bigl(\mu x^1+(1-\mu)x^2\bigr)=\mu\,G(x^1)+(1-\mu)\,G(x^2),\qquad G(x)=\sum_p g_p x_p .
--   $$
--
--   So, for affine travel times, the equilibrium curve and the emission curve can be followed along straight segments as long as the tight support is unchanged. This is the step that a support-tracing algorithm needs.
--
--
--   **Citation note.** The page numbers in the Lean docstring are off: in arXiv:2508.09280v2 the active supports (12)–(13) and Lemma 5.3 are on p. 29, and Lemma 5.4 and (14) are on p. 30.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.2: active supports (12)-(13) and polyhedron P(S), Lemma 5.3 (p. 29); convex combination (14) (p. 30); Section 7 (Conclusion), p. 40: extending the algorithms beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: equilibria with a common tight support interpolate affinely in the
price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 5.2, active supports (12)–(13), pp. 32–33, where the equilibrium
curve is affine on every price interval with a fixed active support; Section 7, p. 40: "extend
the efficient algorithms beyond separable piecewise-affine travel times"). Let the travel times
be affine, `τ_p(x) = ∑_q A_{p,q} x_q + b_p` (not necessarily separable or symmetric), and the
externality factors constant. Let `x₁, x₂` be feasible flows and `λ₁, λ₂` prices such that every
path used by `x₁` or by `x₂` is a cheapest path of its commodity both for `c^{λ₁}(x₁)` and for
`c^{λ₂}(x₂)` (a common tight support). Then for every `μ ∈ [0, 1]` the flow
`μ x₁ + (1 − μ) x₂` is a Wardrop equilibrium at the price `μ λ₁ + (1 − μ) λ₂`, and its total
externality is `μ G(x₁) + (1 − μ) G(x₂)`. -/
theorem section_7_affine_support_interpolation (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ)
    (hf₁ : x₁ ∈ N.feasible) (hf₂ : x₂ ∈ N.feasible) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    (∀ (i : N.I) (p : N.P i), (0 < x₁ ⟨i, p⟩ ∨ 0 < x₂ ⟨i, p⟩) → ∀ q : N.P i,
      c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, q⟩ ∧ c l₂ x₂ ⟨i, p⟩ ≤ c l₂ x₂ ⟨i, q⟩) →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      μ • x₁ + (1 - μ) • x₂ ∈ N.WE1 τ g0 (μ * l₁ + (1 - μ) * l₂) ∧
      N.G1 g0 (μ • x₁ + (1 - μ) • x₂) = μ * N.G1 g0 x₁ + (1 - μ) * N.G1 g0 x₂ := by sorry

end CarbonPricingTraffic
