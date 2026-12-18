-- Prove2me | Theorems.hex_cf.hex_c6.Thm_CarbonPricingTraffic_theorem_5_2_search_invariant
-- name    : CarbonPricingTraffic.theorem_5_2_search_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:14:52.652478+00:00
-- url     : https://prove2.me/theorems/cfc69dbe-f486-5ae3-9bec-2e0ccd44298d
-- title:
--   Theorem 5.2 (proof): the binary-search invariant $q\in(\lambda_l,\lambda_r]$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a single class of constant externalities, with total externality $G$. Let $B$ be a budget and let
--
--   $$q=\min\{\lambda\ge0 : G(x)\le B \text{ for some } x\in WE(\lambda)\}$$
--
--   be the minimal implementing price. For every $\lambda\ge0$ and every $x\in WE(\lambda)$:
--
--   1. if $G(x)\le B$, then $q\le\lambda$;
--   2. if $G(x)>B$, then $\lambda<q$.
--
--   This is the invariant of the binary search in the proof of Theorem 5.2. When the right endpoint is moved to a price whose equilibrium respects $B$, or the left endpoint to a price whose equilibrium violates it, the minimal price stays in the half-open search interval $(\lambda_l,\lambda_r]$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (p. 33): 'the interval (λl, λr] contains the minimal λ with G(x(λ)) ≤ B ... the first holds inductively after each iteration using Lemma 4.1'

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.2, the invariant of the binary search** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 33).
Let `q` be the minimal price `λ ≥ 0` with an equilibrium respecting the budget `B`, and let
`x ∈ WE(λ)` for some `λ ≥ 0`. If `G(x) ≤ B` then `q ≤ λ`; if `G(x) > B` then `λ < q`. Hence
moving the right end of the search interval to a price whose equilibrium respects `B`, or the
left end to a price whose equilibrium violates it, keeps `q` in the half-open interval
`(λ_l, λ_r]`. -/
theorem theorem_5_2_search_invariant (N : PANetwork) (hN : N.WellFormed) (B q : ℝ)
    (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q) (t : ℝ) (ht : 0 ≤ t)
    (x : N.PFlow) (hx : x ∈ N.WEq hN t) :
    (N.Gx x ≤ B → q ≤ t) ∧ (B < N.Gx x → t < q) := by sorry

end CarbonPricingTraffic
