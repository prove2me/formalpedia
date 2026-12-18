-- Prove2me | Theorems.hex_d3.hex_49.Thm_CarbonPricingTraffic_claim_5_1_general
-- name    : CarbonPricingTraffic.claim_5_1_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:35:03.791402+00:00
-- url     : https://prove2.me/theorems/d34954b5-f0bc-543b-b863-02bdb4792b25
-- title:
--   Claim 5.1 for continuous costs: $L(S)$ is closed for closed $S\subseteq\mathbb R^J$
-- statement:
--   Let the travel times $\tau$ and the externality functions $g_j$ ($j\in J$) be continuous on the feasible set $F$, and write $G(x)=(G_j(x))_{j\in J}$. For every closed set $S\subseteq\mathbb R^J$, the set of prices
--   $$
--   L(S)=\big\{\lambda\in\mathbb R^J_{\ge0}\ :\ \exists\,x\in\mathrm{WE}(\lambda)\ \text{with}\ G(x)\in S\big\}
--   $$
--   is closed.
--
--   Claim 5.1 states this for a single externality class with constant externality functions and travel times with a convex potential, and uses it to show that the market-equilibrium prices form a closed interval (Lemma 5.6). The statement holds without potentials and for any number of continuous externality classes. For example, with $S=\{G\le B\}$ the set of prices at which some equilibrium respects $B$ is closed. So whenever it is nonempty and bounded below, it has a least element: a minimal implementing price exists.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Claim 5.1 and its proof (p. 34), generalized to continuous costs and several classes

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Claim 5.1 for continuous costs and several externality classes** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Claim 5.1 and its proof,
p. 34, without potentials). Let `τ` and every `g_j` be continuous on `F`, and let `S ⊆ ℝ^J` be
closed. Then the set of prices
`L(S) = {λ ∈ ℝ^J_{≥0} | ∃ x ∈ WE(λ) : (G_j(x))_j ∈ S}`
is closed. -/
theorem claim_5_1_general (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (S : Set (J → ℝ)) (hS : IsClosed S) :
    IsClosed {lam : J → ℝ | (∀ j, 0 ≤ lam j) ∧
      ∃ x ∈ N.WE τ g lam, (fun j => Inst.totalExt g j x) ∈ S} := by sorry

end CarbonPricingTraffic
