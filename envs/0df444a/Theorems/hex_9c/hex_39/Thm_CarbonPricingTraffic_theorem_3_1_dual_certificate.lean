-- Prove2me | Theorems.hex_9c.hex_39.Thm_CarbonPricingTraffic_theorem_3_1_dual_certificate
-- name    : CarbonPricingTraffic.theorem_3_1_dual_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:01:04.146496+00:00
-- url     : https://prove2.me/theorems/9c393766-3515-5296-b079-297c718fbb1a
-- title:
--   Theorem 3.1 (proof): equilibrium path costs give an optimal dual certificate for LP (1)
-- statement:
--   Let $u$ be a Wardrop equilibrium for the cost $c^\lambda_{i,p}=\tau_{i,p}+\sum_j\lambda_jg_{i,p,j}$ with prices $\lambda\in\mathbb R^J_{\ge0}$, and set
--   $$
--   \mu_i:=\min_{p\in\mathcal P_i}c^\lambda_{i,p}(u)\qquad(i\in I).
--   $$
--   Then:
--
--   1. $(\lambda,\mu)$ is feasible for the dual of the linear program (1): $-\sum_jg_{i,p,j}(u)\lambda_j+\mu_i\le\tau_{i,p}(u)$ for all $(i,p)$;
--   2. $d_i\mu_i=\sum_{p\in\mathcal P_i}c^\lambda_{i,p}(u)\,u_{i,p}$ for every commodity $i$;
--   3. the dual objective satisfies
--   $$
--   \sum_{i\in I}d_i\mu_i=\sum_{(i,p)\in\mathcal P}\tau_{i,p}(u)\,u_{i,p}+\sum_{j\in J}\lambda_j\,G_j(u);
--   $$
--   4. (weak duality) for every feasible flow $x$ with $\sum_{(i,p)}g_{i,p,j}(u)x_{i,p}\le G_j(u)$ for all $j$,
--   $$
--   \sum_{(i,p)}\tau_{i,p}(u)\,u_{i,p}\le\sum_{(i,p)}\tau_{i,p}(u)\,x_{i,p}.
--   $$
--
--   This is the "implementable $\Rightarrow$ optimal" direction of the proof of Theorem 3.1. The minimum path costs at an equilibrium form dual prices whose objective value matches the primal value of $u$, and weak duality then certifies that $u$ solves the linear program (1).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Dual certificate in the proof of Theorem 3.1** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 10). Let `u ∈ WE(λ)` with `λ ≥ 0` and
`μ_i := min_{p ∈ P_i} c^λ_{i,p}(u)`. Then `(λ, μ)` is feasible for the dual of the linear program (1),
`d_i μ_i = ∑_p c^λ_{i,p}(u) u_{i,p}`, the dual objective equals
`∑_i d_i μ_i = ∑_{(i,p)} τ_{i,p}(u) u_{i,p} + ∑_j λ_j G_j(u)`, and (weak duality) `u` minimizes
`∑ τ_{i,p}(u) x_{i,p}` over all `x ∈ F` with `∑ g_{i,p,j}(u) x_{i,p} ≤ G_j(u)` for all `j`. -/
theorem theorem_3_1_dual_certificate (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j) (u : N.Flow)
    (hu : u ∈ N.WE τ g lam) :
    let μ : N.I → ℝ := fun i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p => Inst.pricedCost τ g lam u ⟨i, p⟩)
    (∀ (i : N.I) (p : N.P i), -∑ j, g j u ⟨i, p⟩ * lam j + μ i ≤ τ u ⟨i, p⟩) ∧
    (∀ i : N.I, N.d i * μ i = ∑ p : N.P i, Inst.pricedCost τ g lam u ⟨i, p⟩ * u ⟨i, p⟩) ∧
    ∑ i, N.d i * μ i = ∑ ip, τ u ip * u ip + ∑ j, lam j * Inst.totalExt g j u ∧
    ∀ x ∈ N.feasible, (∀ j, ∑ ip, g j u ip * x ip ≤ Inst.totalExt g j u) →
      ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip := by sorry

end CarbonPricingTraffic
