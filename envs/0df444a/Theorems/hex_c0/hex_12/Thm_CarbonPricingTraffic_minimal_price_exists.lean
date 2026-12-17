-- Prove2me | Theorems.hex_c0.hex_12.Thm_CarbonPricingTraffic_minimal_price_exists
-- name    : CarbonPricingTraffic.minimal_price_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:29.594522+00:00
-- url     : https://prove2.me/theorems/c0127e79-5ee6-5b47-af8e-1d82b3bf7edf
-- title:
--   Theorem 5.2 (existence part) — the minimal price implementing a feasible budget exists
-- statement:
--   Let $G=(V,E)$ be a Section 5 network: a single externality class, separable, piecewise affine, continuous and strictly increasing travel times, and constant edge externalities $g_e\ge0$. Write $G(x)=\sum_e g_ex_e$ for the total externality of a flow $x$. Let $B\ge0$ be a feasible budget, i.e. some feasible flow $y$ satisfies $G(y)\le B$.
--
--   **Existence of the minimal price.** The set of implementing prices
--
--   $$
--   \Lambda_B=\{\lambda\ge0\mid \exists\,x\in WE(\lambda):\ G(x)\le B\}
--   $$
--
--   has a least element $\lambda^*=\min\Lambda_B$.
--
--   This is the existence claim implicit in Theorem 5.2: the minimal price $\lambda$ with $G(x(\lambda))\le B$, which the binary search of Theorem 5.2 computes, is well defined. Nonemptiness of $\Lambda_B$ follows from Corollary 3.1 (every feasible budget is implementable for one externality class). The least element exists because $\Lambda_B$ is closed and bounded below.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 32, Theorem 5.2 (the minimal price λ with G(x(λ)) ≤ B); Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.2, existence part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32). For a Section 5 network and a feasible
budget `B ≥ 0`, the minimal price `λ ≥ 0` with `G(x(λ)) ≤ B` exists: the set
`{λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B}` has a least element. -/
theorem minimal_price_exists (N : PANetwork) (hN : N.WellFormed) (B : ℝ) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    ∃ q : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q := by sorry

end CarbonPricingTraffic
