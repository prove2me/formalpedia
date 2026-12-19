-- Prove2me | Theorems.hex_ba.hex_d5.Thm_CarbonPricingTraffic_section_7_affine_multi_reciprocity
-- name    : CarbonPricingTraffic.section_7_affine_multi_reciprocity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:26:43.072128+00:00
-- url     : https://prove2.me/theorems/bad52c77-b88c-5513-80c9-c73e85b0e2ac
-- title:
--   Symmetric affine travel times: exact reciprocity of finite multi-pollutant price changes
-- statement:
--   For symmetric affine travel times, the response of equilibrium emissions to price changes is exactly reciprocal on any region of price vectors where the set of cheapest paths does not change. No differentiability assumption is needed.
--
--   Let the path travel times be affine, $\tau(x) = A x + b$, with a symmetric matrix $A$ ($A_{pq} = A_{qp}$). Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p(x) = \tau_p(x) + \sum_j \lambda_j g_{j,p}$. Let $\lambda_0, u, w \in \mathbb{R}^J$ and take equilibria
--   $$
--   x_0 \in \mathrm{WE}(\lambda_0), \qquad x_1 \in \mathrm{WE}(\lambda_0 + u), \qquad x_2 \in \mathrm{WE}(\lambda_0 + w).
--   $$
--   Assume the three equilibria have the same tight sets: for every path $p$ of a commodity $i$, $p$ is a cheapest path of $i$ at $x_0$ (under $c^{\lambda_0}$) if and only if it is one at $x_1$ (under $c^{\lambda_0+u}$), and if and only if it is one at $x_2$ (under $c^{\lambda_0+w}$). Then
--   $$
--   \sum_{j \in J} u_j \bigl(G_j(x_2) - G_j(x_0)\bigr) = \sum_{j \in J} w_j \bigl(G_j(x_1) - G_j(x_0)\bigr).
--   $$
--
--   Taking $u = s\,e_k$ and $w = s\,e_j$ gives
--   $$
--   G_j(x(\lambda_0 + s e_k)) - G_j(x_0) = G_k(x(\lambda_0 + s e_j)) - G_k(x_0) .
--   $$
--   A price step of size $s$ on pollutant $k$ changes the emissions of $j$ exactly as much as the same step on $j$ changes the emissions of $k$. This is the finite-difference counterpart of [lemma_4_1_multi_cross_price_symmetry](p2m:theorem/1e15cf78-9d43-5455-ba5b-1942b0d97b50). It holds on each region where Lemma 5.4 of the source makes the equilibrium affine in the price, here for non-separable symmetric affine travel times. It complements the energy identity [section_7_affine_emission_change_identity_multi](p2m:theorem/c88d738f-c046-57ae-9a24-6d1cda0ebf48).
--
--   **Formalization Note.** "Cheapest" means $c^\lambda_{i,p}(x) \le c^\lambda_{i,q}(x)$ for all $q \in P_i$. Neither monotonicity of $A$ nor nonnegativity of the prices is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Lemma 5.4 and (14) (p. 30, affine dependence on a common support); Section 7 (pp. 39-40, beyond separable piecewise-affine travel times).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Symmetric affine travel times, several pollutants: exact reciprocity of finite price changes
on a support region** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: pricing multiple pollutants, Section 1, p. 4; Lemma 5.4 and (14), p. 30, where
equilibria with a common support move affinely with the price; and the call in Section 7, pp. 39–40,
to go beyond separable piecewise-affine travel times). Let `τ(x) = A x + b` with `A` symmetric, let
the externalities be constant, `g_{j,p}`, and let `x₀ ∈ WE(λ₀)`, `x₁ ∈ WE(λ₀ + u)` and
`x₂ ∈ WE(λ₀ + w)` have the same tight sets: a path is a cheapest path of its commodity at `x₀`
exactly when it is one at `x₁`, and exactly when it is one at `x₂`. Then
`∑_j u_j (G_j(x₂) − G_j(x₀)) = ∑_j w_j (G_j(x₁) − G_j(x₀))`. -/
theorem section_7_affine_multi_reciprocity (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (hsym : ∀ p q, A p q = A q p) (b : N.Path → ℝ)
    (g0 : J → N.Path → ℝ) (l₀ u w : J → ℝ) (x₀ x₁ x₂ : N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₀ ∈ N.WE τ (Inst.constExt g0) l₀ → x₁ ∈ N.WE τ (Inst.constExt g0) (l₀ + u) →
    x₂ ∈ N.WE τ (Inst.constExt g0) (l₀ + w) →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c (l₀ + u) x₁ ip ≤ c (l₀ + u) x₁ ⟨ip.1, q⟩)) →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c (l₀ + w) x₂ ip ≤ c (l₀ + w) x₂ ⟨ip.1, q⟩)) →
    ∑ j, u j * (Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₀) =
      ∑ j, w j * (Inst.totalExt (Inst.constExt g0) j x₁ -
        Inst.totalExt (Inst.constExt g0) j x₀) := by sorry

end CarbonPricingTraffic
