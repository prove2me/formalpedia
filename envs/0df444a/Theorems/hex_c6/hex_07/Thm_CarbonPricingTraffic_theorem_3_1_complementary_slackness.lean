-- Prove2me | Theorems.hex_c6.hex_07.Thm_CarbonPricingTraffic_theorem_3_1_complementary_slackness
-- name    : CarbonPricingTraffic.theorem_3_1_complementary_slackness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:39.914134+00:00
-- url     : https://prove2.me/theorems/c60743f8-f4bf-575c-beea-df285ccaa088
-- title:
--   Theorem 3.1 (proof): complementary slackness for LP (1) yields a Wardrop equilibrium
-- statement:
--   Let $u\in F$ be a feasible flow, and let $(\lambda,\mu)\in\mathbb R^J\times\mathbb R^I$ satisfy the constraints of the dual of the linear program (1),
--   $$
--   -\sum_{j\in J}g_{i,p,j}(u)\,\lambda_j+\mu_i\le\tau_{i,p}(u)\qquad\text{for all }(i,p)\in\mathcal P,
--   $$
--   with equality whenever $u_{i,p}>0$ (complementary slackness). Then:
--
--   1. $\mu_i\le c^\lambda_{i,p}(u)$ for every path $p$ of commodity $i$, where $c^\lambda_{i,p}=\tau_{i,p}+\sum_j\lambda_jg_{i,p,j}$;
--   2. $c^\lambda_{i,p}(u)=\mu_i$ for every used path ($u_{i,p}>0$); hence $\mu_i=\min_{p\in\mathcal P_i}c^\lambda_{i,p}(u)$ whenever commodity $i$ uses some path;
--   3. $u$ is a Wardrop equilibrium with respect to $c^\lambda$, i.e. $u\in WE(\lambda)$.
--
--   This is the "optimal $\Rightarrow$ implementable" direction of the proof of Theorem 3.1. The optimal dual prices $\lambda$ of (1) implement every optimal primal solution $u$, because complementary slackness turns the dual constraints into the Wardrop conditions.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.1 (converse direction), pp. 10-11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Converse direction in the proof of Theorem 3.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 10–11). Let `u ∈ F`, and let `(λ, μ)`
satisfy the dual constraints of (1), `-∑_j g_{i,p,j}(u) λ_j + μ_i ≤ τ_{i,p}(u)` for all `(i, p)`, with
the constraint tight whenever `u_{i,p} > 0` (complementary slackness). Then
`μ_i = min_{p ∈ P_i} c^λ_{i,p}(u)` on every used path, and `u` is a Wardrop equilibrium for `c^λ`. -/
theorem theorem_3_1_complementary_slackness (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (lam : J → ℝ) (μ : N.I → ℝ) (u : N.Flow)
    (hu : u ∈ N.feasible)
    (hdual : ∀ (i : N.I) (p : N.P i), -∑ j, g j u ⟨i, p⟩ * lam j + μ i ≤ τ u ⟨i, p⟩)
    (htight : ∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ →
      -∑ j, g j u ⟨i, p⟩ * lam j + μ i = τ u ⟨i, p⟩) :
    (∀ (i : N.I) (p : N.P i), μ i ≤ Inst.pricedCost τ g lam u ⟨i, p⟩) ∧
    (∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ → Inst.pricedCost τ g lam u ⟨i, p⟩ = μ i) ∧
    u ∈ N.WE τ g lam := by sorry

end CarbonPricingTraffic
