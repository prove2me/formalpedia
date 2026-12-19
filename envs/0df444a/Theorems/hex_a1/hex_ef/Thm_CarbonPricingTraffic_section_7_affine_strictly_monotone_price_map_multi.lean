-- Prove2me | Theorems.hex_a1.hex_ef.Thm_CarbonPricingTraffic_section_7_affine_strictly_monotone_price_map_multi
-- name    : CarbonPricingTraffic.section_7_affine_strictly_monotone_price_map_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:55.038529+00:00
-- url     : https://prove2.me/theorems/a1ef3a6f-0f32-5538-8d34-216dbf6cca01
-- title:
--   Strictly monotone affine travel times: continuous piecewise-affine equilibrium map in the price vector
-- statement:
--   This is the several-pollutant counterpart of the piecewise-affine equilibrium curve of Section 5. For strictly monotone, possibly non-separable, affine travel times, the equilibrium is a continuous function of the price vector. Its domain $\mathbb{R}^J$ splits into at most $2^{|P|}$ convex regions, and on each region the flow and all emissions depend affinely on the prices.
--
--   Let the path travel times be affine, $\tau(x) = A x + b$, with $A$ strictly monotone: $\langle z, A z\rangle > 0$ for all $z \ne 0$. Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p(x) = \tau_p(x) + \sum_j \lambda_j g_{j,p}$. Then:
--
--   1. There is a continuous map $x : \mathbb{R}^J \to \mathbb{R}^P$ with $\mathrm{WE}(\lambda) = \{x(\lambda)\}$ for every price vector $\lambda$.
--   2. For each $\lambda$, let $S(\lambda)$ be the set of tight paths at $x(\lambda)$: the paths that are cheapest for their commodity under $c^\lambda$. There is a finite family $\mathcal F$ of path sets with $|\mathcal F| \le 2^{|P|}$ and $S(\lambda) \in \mathcal F$ for all $\lambda$.
--   3. For each $S_0 \in \mathcal F$, the region $\{\lambda : S(\lambda) = S_0\}$ is convex, and the equilibrium is affine on it. For $\lambda_1, \lambda_2$ in the region and $\mu \in [0,1]$,
--   $$
--   S(\mu\lambda_1 + (1-\mu)\lambda_2) = S_0, \qquad x(\mu\lambda_1 + (1-\mu)\lambda_2) = \mu\, x(\lambda_1) + (1-\mu)\, x(\lambda_2),
--   $$
--   and $G_j(x(\mu\lambda_1 + (1-\mu)\lambda_2)) = \mu\, G_j(x(\lambda_1)) + (1-\mu)\, G_j(x(\lambda_2))$ for every $j$.
--
--   Theorem 5.1 of the source computes the piecewise-affine curve $\lambda \mapsto x(\lambda)$ for one pollutant and separable piecewise-affine travel times, and Lemma 5.4 is its interpolation step. Section 7 asks to extend the algorithms beyond separable travel times, and Section 1 proposes separate prices for several pollutants. This theorem gives the structural basis for both extensions. It generalizes the one-price result [section_7_affine_strictly_monotone_curve](p2m:theorem/a59f8238-d7e3-57ea-a045-0048774cec1c) to price vectors.
--
--   **Formalization Note.** "Tight" means $c^\lambda_{i,p}(x(\lambda)) \le c^\lambda_{i,q}(x(\lambda))$ for all $q \in P_i$. $\mathcal F$ is the family of all subsets of $P$. The statement holds for all real price vectors, not only nonnegative ones.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.1 (p. 27) and Lemma 5.4 with (14) (p. 30), for one pollutant and separable travel times; "Pricing multiple pollutants" (Section 1, p. 4); Section 7 (pp. 39-40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times, several pollutants: the equilibrium is a continuous,
piecewise affine function of the price vector with at most `2^|P|` convex pieces** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: Theorem 5.1,
p. 27, and Lemma 5.4 with (14), p. 30, for one pollutant and separable travel times; pricing multiple
pollutants, Section 1, p. 4; Section 7, pp. 39–40). Let `τ(x) = A x + b` with `⟨z, A z⟩ > 0` for
`z ≠ 0`, and constant externalities `g_{j,p}`. Then there is a continuous map `λ ↦ x(λ)` on `ℝ^J`
with `WE(λ) = {x(λ)}`. Let `S(λ)` be the set of tight paths (cheapest paths of their commodity) at
`x(λ)`. Then some finite family `F` of path sets with `|F| ≤ 2^|P|` contains every `S(λ)`. Each class
`{λ : S(λ) = S₀}` is convex, and on it `x(·)` and every `G_j(x(·))` are affine. -/
theorem section_7_affine_strictly_monotone_price_map_multi (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : (J → ℝ) → N.Flow, Continuous xf ∧
      (∀ (l : J → ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g0) l ↔ y = xf l) ∧
      let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
      let S : (J → ℝ) → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧ (∀ l, S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ (l₁ l₂ : J → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          S (μ • l₁ + (1 - μ) • l₂) = S₀ ∧
          xf (μ • l₁ + (1 - μ) • l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
          ∀ j, Inst.totalExt (Inst.constExt g0) j (xf (μ • l₁ + (1 - μ) • l₂)) =
            μ * Inst.totalExt (Inst.constExt g0) j (xf l₁) +
              (1 - μ) * Inst.totalExt (Inst.constExt g0) j (xf l₂) := by sorry

end CarbonPricingTraffic
