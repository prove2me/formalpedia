-- Prove2me | Theorems.hex_c3.hex_33.Thm_CarbonPricingTraffic_equilibrium_loads_continuous
-- name    : CarbonPricingTraffic.equilibrium_loads_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:24:34.955899+00:00
-- url     : https://prove2.me/theorems/c3331bc0-3183-5828-b433-ed224565ce14
-- title:
--   Equilibrium edge loads $\lambda\mapsto x_e(\lambda)$ are continuous
-- statement:
--   Let $G=(V,E)$ be a Section 5 network: commodities $i\in I$ with demands $d_i>0$, separable, continuous, strictly increasing, piecewise affine travel times $\tau_e$, and edge charges $g_e\ge0$. Let $WE(\lambda)$ be the set of Wardrop equilibria for the priced costs $c^\lambda_e(x_e)=\tau_e(x_e)+\lambda g_e$. Because the costs are strictly increasing, all equilibria in $WE(\lambda)$ have the same edge loads $x_e(\lambda)$, $e\in E$.
--
--   **Claim.** Let $\ell:[0,\infty)\to\mathbb R^E$ be such that, for every $\lambda\ge0$, $\ell(\lambda)$ is the edge-load vector of some equilibrium $x\in WE(\lambda)$, i.e. $\ell_e(\lambda)=x_e$ for all $e$. Then
--   $$
--   \lambda\;\longmapsto\;\ell(\lambda)=\big(x_e(\lambda)\big)_{e\in E}
--   $$
--   is continuous on $[0,\infty)$.
--
--   This is the continuity part of Theorem 5.1 at the level of edge loads. Composed with continuous functions of the loads, it gives continuity of, e.g., the total externality $G(x(\lambda))$ and the total travel time as functions of the price.
--
--   **Formalization Note.** Flows are path flows (`PFlow`), and `load y e` is the load $\sum_{p\ni e}y_p$ of edge $e$. Since the selection $\ell$ is given by hypothesis, no choice of equilibrium is made in the statement.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27 (continuity of λ ↦ x(λ)) and the uniqueness of edge loads stated on p. 26; proof of Theorem 5.1, p. 31

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- Continuity of the equilibrium edge loads (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27 ("there is a continuous ...
function `λ ↦ x(λ)` mapping every `λ ≥ 0` to a Wardrop equilibrium"), at the level of the
edge loads `x_e(λ)`, which are unique by strict monotonicity of the costs, p. 26). If `ℓ(λ)` is the
edge-load vector of some equilibrium in `WE(λ)` for every `λ ≥ 0`, then `λ ↦ ℓ(λ)` is continuous on
`[0, ∞)`. -/
theorem equilibrium_loads_continuous (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ContinuousOn ℓ (Set.Ici 0) := by sorry

end CarbonPricingTraffic
