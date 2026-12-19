-- Prove2me | Theorems.hex_c3.hex_36.Thm_CarbonPricingTraffic_section_5_equilibrium_set_constant_tail
-- name    : CarbonPricingTraffic.section_5_equilibrium_set_constant_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:00:03.782172+00:00
-- url     : https://prove2.me/theorems/c33647dc-e212-5d0a-8bcc-5fa92deac90f
-- title:
--   Equilibria on minimum-externality paths persist; the equilibrium set is constant for large prices
-- statement:
--   The proof of Theorem 5.1 (p. 30) uses that for prices $\lambda\ge\lambda_{\max}$ only paths with minimal externality are used in an equilibrium, and that "any equilibrium at $\lambda_{\max}$ remains an equilibrium for all larger prices". This theorem proves both facts for general instances with constant externalities, without the piecewise-affine structure.
--
--   Consider a network with commodities $i\in I$, travel times $\tau_p(x)$ and constant externality factors $g_p$, and write
--   $$m_i=\min_{p\in P_i}g_{i,p}$$
--   for the least externality of commodity $i$. Let $WE(t)$ denote the Wardrop equilibria at price $t$.
--
--   1. **Persistence.** If $x\in WE(t_1)$ uses only minimum-externality paths ($x_{i,p}>0$ implies $g_{i,p}=m_i$) and $t_1\le t_2$, then $x\in WE(t_2)$.
--   2. **Constant tail.** If the travel times are bounded, $0\le\tau_p(x)\le M$ for all feasible $x$ and all paths $p$, then there is a threshold $t_0\ge0$ such that
--   $$WE(t)=WE(t_0)\qquad\text{for every }t\ge t_0 .$$
--
--   Raising the price on minimum-externality paths adds the same amount to all of them, and it makes every other path of the commodity even more expensive. Once the price exceeds the largest possible travel-time difference divided by the smallest positive externality gap, the equilibrium set no longer changes. This justifies extending the equilibrium curve of Theorem 5.1 constantly to $[\lambda_{\max},\infty)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30 (constant tail for λ ≥ λ_max, via Corollary 3.1)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The equilibrium set is constant for large prices** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 30: "for
`λ ≥ λ_max` only paths with minimal externality are used in an equilibrium. On minimum-externality
paths, increasing the price adds the same cost to every such path of a commodity. Hence, any
equilibrium at `λ_max` remains an equilibrium for all larger prices"; here for general instances
with bounded travel times). Let the externality factors `g` be constant and write
`m_i = min_{p ∈ P_i} g_{i,p}`. Then
1. (persistence) if `x ∈ WE(t₁)` uses only minimum-externality paths and `t₁ ≤ t₂`, then
   `x ∈ WE(t₂)`;
2. (constant tail) if `0 ≤ τ ≤ M` on the feasible flows, there is `t₀ ≥ 0` with `WE(t) = WE(t₀)`
   for every `t ≥ t₀`. -/
theorem section_5_equilibrium_set_constant_tail (N : Inst) (τ : N.Flow → N.Flow)
    (g0 : N.Path → ℝ) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ x ∈ N.WE1 τ g0 t₁, (∀ ip, 0 < x ip → g0 ip = m ip.1) →
      x ∈ N.WE1 τ g0 t₂) ∧
    (∀ M : ℝ, (∀ x ∈ N.feasible, ∀ ip, 0 ≤ τ x ip ∧ τ x ip ≤ M) →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → N.WE1 τ g0 t = N.WE1 τ g0 t₀) := by sorry

end CarbonPricingTraffic
