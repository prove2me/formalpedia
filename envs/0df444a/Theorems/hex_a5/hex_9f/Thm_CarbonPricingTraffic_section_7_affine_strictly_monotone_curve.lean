-- Prove2me | Theorems.hex_a5.hex_9f.Thm_CarbonPricingTraffic_section_7_affine_strictly_monotone_curve
-- name    : CarbonPricingTraffic.section_7_affine_strictly_monotone_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:13.762089+00:00
-- url     : https://prove2.me/theorems/a59f8238-d7e3-57ea-a045-0048774cec1c
-- title:
--   Strictly monotone affine travel times: unique, piecewise-affine equilibrium curve with at most $2^{|P|}$ pieces
-- statement:
--   Theorem 5.1 of the source (p. 27) shows that for separable, piecewise-affine travel times the equilibrium edge loads form a continuous piecewise-affine curve in the carbon price. This result establishes the corresponding structure for general, not necessarily separable or symmetric, affine travel times that are strictly monotone. Section 7 lists this extension as an open direction.
--
--   **Setting.** Consider a traffic network with commodities $i$ and path sets $\mathcal P_i$. The travel times are
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   where $A$ is strictly monotone: $\langle z, Az \rangle > 0$ for every nonzero $z$. There is one pollutant with constant path factors $g_p$, and the priced cost at carbon price $\lambda$ is $c^\lambda_p(x) = \tau_p(x) + \lambda g_p$.
--
--   **Claim.** There is a function $\lambda \mapsto x(\lambda)$ with the following properties.
--
--   1. For every price $\lambda$, $x(\lambda)$ is the unique Wardrop equilibrium at $\lambda$.
--   2. Let $S(\lambda)$ be the tight support of $x(\lambda)$, the set of paths that are cheapest for their commodity, and let $G(\lambda) = \sum_p g_p\, x_p(\lambda)$ be the total emission. There is a family $\mathcal F$ of at most $2^{|\mathcal P|}$ path sets that contains every $S(\lambda)$ with $\lambda \ge 0$. For each $S_0 \in \mathcal F$, the price set $\{\lambda \ge 0 : S(\lambda) = S_0\}$ is convex, and both $x$ and $G$ are affine on it.
--
--   In particular, the price–equilibrium and price–emission curves are piecewise affine with at most $2^{|\mathcal P|}$ pieces, with no uniqueness assumption beyond strict monotonicity of $A$. Strict monotonicity holds, for example, when the symmetric part $A + A^{\top}$ is positive definite.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1 (p. 27) for separable piecewise-affine travel times; existence of Wardrop equilibria, Section 3.1 (p. 10); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times: the equilibrium curve exists, is unique, and is
piecewise affine with at most `2^|P|` pieces** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, for separable piecewise-affine
travel times; existence of equilibria, Section 3.1, p. 10; Lemma 5.4 and (14), p. 30; Section 7,
p. 40, extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric), and constant externality factors `g`. Then there is a
function `λ ↦ x(λ)` such that
1. for every price `λ`, `x(λ)` is the unique Wardrop equilibrium at `λ`;
2. writing `S(λ)` for its tight support and `G(λ) = ∑_p g_p x_p(λ)`, there is a family `F` of
   at most `2^|P|` path sets containing every `S(λ)`, `λ ≥ 0`, such that for each `S₀ ∈ F` the
   price set `{λ ≥ 0 | S(λ) = S₀}` is convex and both `x` and `G` are affine on it. -/
theorem section_7_affine_strictly_monotone_curve (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
      let S : ℝ → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      let G : ℝ → ℝ := fun l => ∑ p, g0 p * xf l p
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
        (∀ l, 0 ≤ l → S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          S (μ * l₁ + (1 - μ) * l₂) = S₀ ∧
          xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
          G (μ * l₁ + (1 - μ) * l₂) = μ * G l₁ + (1 - μ) * G l₂ := by sorry

end CarbonPricingTraffic
