-- Prove2me | Theorems.hex_5c.hex_44.Thm_CarbonPricingTraffic_section_7_affine_support_intervals
-- name    : CarbonPricingTraffic.section_7_affine_support_intervals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:42:18.833298+00:00
-- url     : https://prove2.me/theorems/5c442cc7-38e0-5ec7-b9ac-d036b2025f43
-- title:
--   Affine travel times: equal tight supports give an interval of prices on which the equilibrium is affine
-- statement:
--   This result extends Lemma 5.4 of the source, which says that the prices sharing an active support form an interval, from separable piecewise-affine travel times to general affine travel times.
--
--   Consider a traffic network with commodities $i \in I$, path sets $\mathcal P_i$ and demands $d_i > 0$. The travel times are affine in the path flow $x$:
--
--   $$
--   \tau_p(x) = \sum_{q} A_{p,q}\, x_q + b_p .
--   $$
--
--   Here $A$ is an arbitrary real matrix, so the map need not be separable or symmetric. There is a single pollutant with constant path externality factors $g_p$, and a carbon price $\lambda \ge 0$ makes the priced cost of path $p$ equal to
--
--   $$
--   c^\lambda_p(x) = \tau_p(x) + \lambda\, g_p .
--   $$
--
--   Assume that for every price $\lambda \ge 0$ the Wardrop equilibrium $x(\lambda)$ of these priced costs exists and is unique. Let the **tight support** $S(\lambda)$ be the set of paths that are cheapest for their own commodity at $x(\lambda)$:
--
--   $$
--   S(\lambda) = \{\, p \in \mathcal P_i : c^\lambda_p(x(\lambda)) \le c^\lambda_q(x(\lambda)) \text{ for all } q \in \mathcal P_i \,\}.
--   $$
--
--   **Claim.** Let $\lambda_1, \lambda_2 \ge 0$ satisfy $S(\lambda_1) = S(\lambda_2)$. Then for every $\mu \in [0,1]$:
--
--   1. the equilibrium at the interpolated price is the interpolated equilibrium,
--   $$
--   x\bigl(\mu\lambda_1 + (1-\mu)\lambda_2\bigr) = \mu\, x(\lambda_1) + (1-\mu)\, x(\lambda_2);
--   $$
--   2. the tight support does not change along the segment: $S(\mu\lambda_1 + (1-\mu)\lambda_2) = S(\lambda_1)$.
--
--   Consequently each set $\{\lambda \ge 0 : S(\lambda) = S\}$ is convex, so it is an interval, and the price-to-equilibrium map $\lambda \mapsto x(\lambda)$ is affine on it.
--
--   The breakpoint structure behind the paper's output-polynomial algorithms (Section 5) therefore survives beyond the separable setting. The equilibrium path, and with it the total emission, is piecewise affine in the price, with one piece for each tight support that occurs. Section 7 asks for exactly this kind of extension.
--
--   **Formalization Note.** Only the flow at nonnegative prices is constrained. Uniqueness is stated as: every element of the equilibrium set at $\lambda \ge 0$ equals $x(\lambda)$. The tight support is defined from the priced costs, with commodity-wise minimality.
--
--
--   **Citation note.** The page numbers in the Lean docstring are off: in arXiv:2508.09280v2 the active supports (12)–(13) and Lemma 5.3 are on p. 29, and Lemma 5.4 and (14) are on p. 30.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.4 (p. 30, Lambda(S) is a closed interval) and active supports (12)-(13) (p. 29); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5d.hex_f7.Thm_CarbonPricingTraffic_section_7_affine_support_interpolation

namespace CarbonPricingTraffic

/-- **Affine travel times: price sets with a common tight support are intervals, and the
equilibrium is affine on them** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Lemma 5.4, p. 33, "Λ(S) is a closed interval", and the
active supports (12)–(13), pp. 32–33, there for separable piecewise-affine travel times;
Section 7, p. 40, extending the algorithms beyond separable piecewise-affine travel times). Let the
travel times be affine, `τ_p(x) = ∑_q A_{p,q} x_q + b_p` (not necessarily separable or symmetric),
the externality factors constant, and suppose that for every price `λ ≥ 0` the Wardrop
equilibrium `x(λ)` is unique. Let `S(λ)` be its tight support, the set of paths that are
cheapest for their commodity at `x(λ)`. If `S(λ₁) = S(λ₂)`, then for every `μ ∈ [0, 1]`
1. `x(μ λ₁ + (1 − μ) λ₂) = μ x(λ₁) + (1 − μ) x(λ₂)`;
2. `S(μ λ₁ + (1 − μ) λ₂) = S(λ₁)`.
In particular every set `{λ ≥ 0 | S(λ) = S}` is convex, and `x` is affine on it. -/
theorem section_7_affine_support_intervals (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (xf : ℝ → N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let S : ℝ → Set N.Path := fun l =>
      {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
    (∀ l, 0 ≤ l → xf l ∈ N.WE1 τ g0 l) → (∀ l, 0 ≤ l → ∀ y ∈ N.WE1 τ g0 l, y = xf l) →
    ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S l₂ →
      xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
      S (μ * l₁ + (1 - μ) * l₂) = S l₁ := by sorry

end CarbonPricingTraffic
