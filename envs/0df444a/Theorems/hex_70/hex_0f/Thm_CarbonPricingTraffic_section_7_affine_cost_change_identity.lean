-- Prove2me | Theorems.hex_70.hex_0f.Thm_CarbonPricingTraffic_section_7_affine_cost_change_identity
-- name    : CarbonPricingTraffic.section_7_affine_cost_change_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:21:16.794305+00:00
-- url     : https://prove2.me/theorems/700fe412-0dc3-5cf7-abe5-b64066e552c6
-- title:
--   Affine travel times on a common support: exact change of equilibrium costs and a trapezoid rule
-- statement:
--   On a price interval with a fixed support, the equilibrium conditions of the source become linear: the potentials satisfy $\pi_{i,w}-\pi_{i,v}=c^\lambda_e(x_e)$ on support edges (polyhedron $P(\mathcal S)$, Lemma 5.3, p. 29; Lemma 5.4 and (14), p. 30). For general, possibly non-separable, affine travel times, this result computes exactly how the commodities' equilibrium costs change between two prices with the same support. It contributes to both the algorithmic extension and the distributional questions of Section 7.
--
--   **Setting.**
--
--   - The travel times are $\tau_p(x)=\sum_q A_{p,q}x_q+b_p$ for an arbitrary real matrix $A$.
--   - There is one pollutant with constant factors $g_p$, and $G(x)=\sum_p g_px_p$ is the total emission.
--   - $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$ have the same tight support: a path is cheapest for its commodity at $(\lambda_1,x^1)$ if and only if it is cheapest at $(\lambda_2,x^2)$.
--
--   Let
--
--   $$
--   \pi^k_i=\min_{p\in\mathcal P_i}c^{\lambda_k}_p(x^k)
--   $$
--
--   be the equilibrium cost of commodity $i$, and write $\Delta=x^2-x^1$ and $\kappa=\lambda_2-\lambda_1$.
--
--   **Claim.** The change of the total equilibrium cost $\sum_i d_i(\pi^2_i-\pi^1_i)$ equals each of
--
--   1. $\langle x^1,A\Delta\rangle+\kappa\,G(x^1)$;
--   2. $\langle x^2,A\Delta\rangle+\kappa\,G(x^2)$.
--
--   3. If $A$ is symmetric, it also equals
--   $$
--   \sum_i d_i(\pi^2_i-\pi^1_i)=\kappa\,\frac{G(x^1)+G(x^2)}2+\frac{\langle x^2,Ax^2\rangle-\langle x^1,Ax^1\rangle}2 ,
--   $$
--   so the trapezoid rule is exact on each support piece.
--
--   The change in the travellers' total generalized cost thus splits into a direct charge effect, $\kappa$ times the emissions, and a congestion effect, $\langle x,A\Delta\rangle$. Subtracting parts 1 and 2 recovers the [exact emission-change identity](p2m:theorem/28839f14-4789-58d4-838a-1db640eb9912).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, active supports (12)-(13), polyhedron P(S) and Lemma 5.3 (p. 29); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40), extension beyond separable piecewise-affine travel times and distributional effects

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: change of the equilibrium costs on a common tight support, and a
trapezoid rule for symmetric costs** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, active supports (12)–(13) and Lemma 5.3, p. 29: on a fixed
support the potentials satisfy `π_{i,w} − π_{i,v} = c^λ_e(x_e)`; Lemma 5.4 and (14), p. 30;
Section 7, p. 40, extending the algorithms beyond separable piecewise-affine travel times, and
distributional effects of pricing). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with an arbitrary matrix
`A`, constant externality factors `g`, `G(x) = ∑_p g_p x_p`, and let `x¹ ∈ WE(λ₁)`, `x² ∈ WE(λ₂)`
have the same tight support. Let `π^k_i = min_{p ∈ P_i} c^{λ_k}_p(x^k)` be the equilibrium cost of
commodity `i` at `(λ_k, x^k)`, `Δ = x² − x¹`, `κ = λ₂ − λ₁`. Then the change of the total
equilibrium cost `∑_i d_i (π²_i − π¹_i)` equals
1. `⟨x¹, A Δ⟩ + κ G(x¹)`, and also
2. `⟨x², A Δ⟩ + κ G(x²)`;
3. if `A` is symmetric, it equals `κ (G(x¹) + G(x²)) / 2 + (⟨x², A x²⟩ − ⟨x¹, A x¹⟩) / 2`
   (the trapezoid rule is exact). -/
theorem section_7_affine_cost_change_identity (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let π : ℝ → N.Flow → N.I → ℝ := fun l x i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => c l x ⟨i, q⟩)
    x₁ ∈ N.WE1 τ g0 l₁ → x₂ ∈ N.WE1 τ g0 l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    (∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        ∑ p, x₁ p * ∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * N.G1 g0 x₁) ∧
    (∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        ∑ p, x₂ p * ∑ q, A p q * (x₂ q - x₁ q) + (l₂ - l₁) * N.G1 g0 x₂) ∧
    ((∀ p q, A p q = A q p) →
      ∑ i, N.d i * (π l₂ x₂ i - π l₁ x₁ i) =
        (l₂ - l₁) * (N.G1 g0 x₁ + N.G1 g0 x₂) / 2 +
          (∑ p, x₂ p * ∑ q, A p q * x₂ q - ∑ p, x₁ p * ∑ q, A p q * x₁ q) / 2) := by sorry

end CarbonPricingTraffic
