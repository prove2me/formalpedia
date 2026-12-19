-- Prove2me | Theorems.hex_79.hex_bc.Thm_CarbonPricingTraffic_section_7_flow_emission_convergence_of_price_convergence
-- name    : CarbonPricingTraffic.section_7_flow_emission_convergence_of_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:36:14.677689+00:00
-- url     : https://prove2.me/theorems/79bc07a7-31fe-5cb9-9841-c41890813798
-- title:
--   Price convergence implies flow and emission convergence: μ²‖x_k − x*‖² ≤ ‖Σ_j (λ_kj − λ*_j) g_j‖²
-- statement:
--   **Convergence of prices implies convergence of the equilibrium flows and of the total emissions, with an explicit Lipschitz bound.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$): $\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle$. There are $J$ externalities with constant factors $g_j\in\mathbb R^{\mathcal P}$ and totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$. For a price vector $\lambda\in\mathbb R^J$, a Wardrop equilibrium of the priced game is a feasible flow that only uses cheapest paths for the costs $\tau_{i,p}(x)+\sum_j\lambda_jg_{j,(i,p)}$.
--
--   Let $x^*$ be a Wardrop equilibrium for prices $\lambda^*$, and let $(\lambda^k)$ be any sequence of price vectors with Wardrop equilibria $x^k$ for $\lambda^k$. Then:
--
--   1. (Lipschitz bound) for every $k$,
--   $$\mu^2\,\|x^k-x^*\|^2\le\sum_{i,p}\Bigl(\sum_j(\lambda^k_j-\lambda^*_j)\,g_{j,(i,p)}\Bigr)^2 ;$$
--   2. (flows) if $\lambda^k\to\lambda^*$, then $x^k\to x^*$;
--   3. (emissions) if $\lambda^k\to\lambda^*$, then $G_j(x^k)\to G_j(x^*)$ for every $j$.
--
--   The result is a generic bridge: any convergence statement for a pricing scheme, whatever the update rule (noisy, delayed, variable step, moving corridor), immediately yields convergence of the traffic pattern and of the emissions, and hence that the caps are met in the limit whenever they are met at $x^*$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. No sign condition on the prices is needed. Convergence is `Filter.Tendsto` in the product topologies on $\mathbb R^J$ and on flows.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone latency map and constant externality factors g_j, if x_k is a Wardrop equilibrium at prices λ_k and x* one at λ*, then μ² ‖x_k − x*‖² ≤ Σ_ip (Σ_j (λ_kj − λ*_j) g_j,ip)²; consequently λ_k → λ* implies x_k → x* and G_j(x_k) → G_j(x*) for every j. -/
theorem section_7_flow_emission_convergence_of_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (lam : ℕ → J → ℝ) (x : ℕ → N.Flow) (hx : ∀ k, x k ∈ N.WE τ (Inst.constExt g0) (lam k))
    (hlam : Filter.Tendsto lam Filter.atTop (nhds ls)) :
    (∀ k, μ ^ 2 * ∑ ip, (x k ip - xstar ip) ^ 2 ≤
      ∑ ip, (∑ j, (lam k j - ls j) * g0 j ip) ^ 2) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) ∧
    ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g0) j xstar)) := by sorry

end CarbonPricingTraffic
