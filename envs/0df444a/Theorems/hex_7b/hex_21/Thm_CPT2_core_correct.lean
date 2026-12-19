-- Prove2me | Theorems.hex_7b.hex_21.Thm_CPT2_core_correct
-- name    : CPT2.core_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:07:52.720769+00:00
-- url     : https://prove2.me/theorems/7b210aed-2402-5525-80c0-ade829627d36
-- title:
--   Carbon pricing: the ellipsoid-based algorithm returns the minimal price
-- statement:
--   Let $D$ be a well-formed rational network (single externality, separable, piecewise-affine, continuous and strictly increasing travel costs) and $B\ge 0$ a budget for which some feasible flow $x$ satisfies $G(x)\le B$. If $q\in\mathbb Q$ is the minimal price, i.e.
--   $$q=\min\{\lambda\ge 0:\ \text{some Wardrop equilibrium } x \text{ at price } \lambda \text{ has } G(x)\le B\},$$
--   then the algorithm `core` of the definition file `CPT2_Core`, run on the input record of $(D,B)$, returns exactly $q$.
--
--   This is the correctness half of Theorem 5.2: the algorithm computes the minimal price that implements the budget. Together with its polynomial running time it yields the theorem.
--
--   **Formalization Note** The minimum is stated as `IsLeast` of the set of admissible prices, and the equality is in $\mathbb Q$.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, Theorem 5.2 (p. 32)

import Definitions.hex_83.hex_3c.Def_CPT2_Core

open CarbonPricingTraffic

theorem CPT2.core_correct (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B)
    (q : ℚ) (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B} (q : ℝ)) :
    CPT2.core (CPT2.toInp D B) = q := by sorry
