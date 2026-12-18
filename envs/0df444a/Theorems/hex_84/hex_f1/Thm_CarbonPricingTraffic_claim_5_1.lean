-- Prove2me | Theorems.hex_84.hex_f1.Thm_CarbonPricingTraffic_claim_5_1
-- name    : CarbonPricingTraffic.claim_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:29.550373+00:00
-- url     : https://prove2.me/theorems/84f1a273-8fec-5dc9-9366-b3031170878d
-- title:
--   Claim 5.1: the price set $L(S)$ is closed
-- statement:
--   Consider the routing model of Section 2 with a single externality class and constant externality factors $g_{i,p}\ge0$. The total externality is $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. The travel times $\tau$ have a convex potential $\Phi$. For a price $\lambda\ge0$, $WE(\lambda)$ is the set of Wardrop equilibria for the priced costs $c^\lambda_{i,p}=\tau_{i,p}+\lambda g_{i,p}$.
--
--   **Claim 5.1.** For every closed set $S\subseteq\mathbb R_{\ge0}$, the set of prices
--   $$
--   L(S)=\{\lambda\in\mathbb R_{\ge0}\ :\ \exists\,x\in WE(\lambda)\ \text{with}\ G(x)\in S\}
--   $$
--   is closed.
--
--   The claim is the topological core of Lemma 5.6. Applied to $S=[0,B]$ and $S=[B,\infty)$, it shows that the minimal implementing price $\underline\lambda=\min L([0,B])$ exists and that the set of market equilibrium prices of a tradable credit scheme is a closed interval.
--
--   **Formalization Note.** $WE(\lambda)$ is `N.WE1 τ g0 λ`, and $G$ is `N.G1 g0`. `IsConvexPotential N.feasible Φ τ` is the platform's convex-potential notion.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Claim 5.1 in the proof of Lemma 5.6, p. 34

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Claim 5.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Claim 5.1 in the proof of Lemma 5.6, p. 34). One externality class with constant
externality factors `g_{i,p} ≥ 0`, travel times `τ` with a convex potential `Φ`. For every closed
`S ⊆ ℝ_{≥0}`, the set `L(S) = {λ ∈ ℝ_{≥0} | ∃ x ∈ WE(λ), G(x) ∈ S}` is closed. -/
theorem claim_5_1 (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (S : Set ℝ) (hS : IsClosed S) (hS0 : S ⊆ Set.Ici 0) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ∈ S} := by sorry

end CarbonPricingTraffic
