-- Prove2me | Theorems.hex_8b.hex_ac.Thm_CarbonPricingTraffic_section_7_affine_symmetric_carbon_poa
-- name    : CarbonPricingTraffic.section_7_affine_symmetric_carbon_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:34:48.375212+00:00
-- url     : https://prove2.me/theorems/8bac8b1f-35be-5fbb-9654-d9033b501a49
-- title:
--   Symmetric non-separable affine travel times: $\beta \le 1/4$ and carbon-inclusive price of anarchy $4/3$
-- statement:
--   Section 3.2 of the source (p. 14) relates implementability to the price of anarchy through the parameter $\beta(\mathcal C)$ of Correa et al. and $(1,\beta)$-smoothness, and it recalls the bound $4/3$ of Roughgarden and Tardos for *separable* affine travel times. This result extends both facts to **non-separable** affine travel times with a symmetric, positive semidefinite interaction matrix, under a carbon price. This is the kind of extension beyond separable travel times called for in Section 7.
--
--   **Setting.**
--
--   - The travel times are
--   $$
--   \tau_p(x)=\sum_q A_{p,q}x_q+b_p ,
--   $$
--   where $A$ is symmetric ($A_{p,q}=A_{q,p}$) and positive semidefinite ($\langle z,Az\rangle\ge0$ for all $z$), and $b\ge0$.
--   - Emission factors are constant, $g_p\ge0$, with total emission $G(x)=\sum_pg_px_p$.
--   - The carbon price is $\sigma\ge0$.
--
--   **Claim.**
--
--   1. ($\beta\le\tfrac14$.) For all nonnegative flows $x,y$,
--   $$
--   \langle\tau(x)-\tau(y),y\rangle\;\le\;\tfrac14\,\langle\tau(x),x\rangle .
--   $$
--   2. (Carbon-inclusive price of anarchy.) Every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ satisfies, for every feasible flow $y$,
--   $$
--   \langle\tau(x),x\rangle+\sigma\,G(x)\;\le\;\tfrac43\,\bigl(\langle\tau(y),y\rangle+\sigma\,G(y)\bigr).
--   $$
--
--   Symmetric affine interactions between paths therefore leave the classical $4/3$ guarantee intact. Examples are links shared by several paths, or symmetric cross-congestion between lanes. An equilibrium under any carbon price costs at most $4/3$ times the optimum of the combined objective "travel time plus priced emissions".
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (p. 14: beta(C) of Correa et al., (1,beta)-smoothness, Roughgarden-Tardos 4/3 for affine functions); Section 1 (p. 4, carbon pricing model); Section 7 (p. 40), beyond separable travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Symmetric non-separable affine travel times: `β ≤ 1/4` and carbon-inclusive price of
anarchy `4/3`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 3.2, p. 14: the parameter `β(C)` of Correa et al., `(1, β)`-smoothness
and the bound `4/3` of Roughgarden and Tardos for (separable) affine functions; carbon pricing
model of Section 1, p. 4; Section 7, p. 40, going beyond separable travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a symmetric positive semidefinite matrix `A`
(`A_{p,q} = A_{q,p}`, `⟨z, A z⟩ ≥ 0`) and `b ≥ 0`, constant emission factors `g ≥ 0` with total
`G(x) = ∑_p g_p x_p`, and a carbon price `σ ≥ 0`. Then
1. `⟨τ(x) − τ(y), y⟩ ≤ (1/4) ⟨τ(x), x⟩` for all nonnegative `x, y`, i.e. `β ≤ 1/4`;
2. every Wardrop equilibrium `x ∈ WE(σ)` satisfies, for every feasible `y`,
   `⟨τ(x), x⟩ + σ G(x) ≤ (4/3) (⟨τ(y), y⟩ + σ G(y))`. -/
theorem section_7_affine_symmetric_carbon_poa (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (hsym : ∀ p q, A p q = A q p)
    (hpsd : ∀ z : N.Flow, 0 ≤ ∑ p, z p * ∑ q, A p q * z q) (hb : ∀ p, 0 ≤ b p)
    (hg : ∀ p, 0 ≤ g0 p) (σ : ℝ) (hσ : 0 ≤ σ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    (∀ x y : N.Flow, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      ∑ p, (τ x p - τ y p) * y p ≤ 1 / 4 * ∑ p, τ x p * x p) ∧
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ p, τ x p * x p + σ * N.G1 g0 x ≤ 4 / 3 * (∑ p, τ y p * y p + σ * N.G1 g0 y) := by sorry

end CarbonPricingTraffic
