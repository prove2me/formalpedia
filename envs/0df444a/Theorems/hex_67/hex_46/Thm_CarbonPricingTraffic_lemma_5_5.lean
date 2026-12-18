-- Prove2me | Theorems.hex_67.hex_46.Thm_CarbonPricingTraffic_lemma_5_5
-- name    : CarbonPricingTraffic.lemma_5_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:17.765492+00:00
-- url     : https://prove2.me/theorems/67469697-044f-5621-8f35-7a1f37875350
-- title:
--   Lemma 5.5 — networks with O(k) nodes and edges whose equilibrium curve has 2^{Ω(k)} edge states
-- statement:
--   There are constants $C,c>0$ such that for every $k\ge1$ there is a well-formed Section 5 network with one commodity and affine edge costs ($K=0$), with at most $Ck$ nodes and at most $Ck$ edges, for which the edge states $(S(\lambda),\ell(\lambda))$ of the Wardrop equilibria at prices $\lambda>0$ number at least $2^{ck}$.
--
--   Differences from the source:
--   - encoding: directed graph G = (V, E), commodities I → nodes Fin nV, edges Fin nE with tail/head, commodities Fin nI (PANetwork); reason: every finite network is isomorphic to one indexed by Fin; simple paths are duplicate-free node-simple edge walks
--   - reading: there exists a network → there exists a well-formed Section 5 network with one commodity and K = 0 (affine costs); reason: Section 5.1 states the lower bound 'even in the single-commodity setting with affine cost functions' (p. 31), which is what the construction gives
--   - encoding: O(k) nodes and edges, at least 2^{Ω(k)} edge states, k ∈ ℕ → ∃ C c > 0 before k; ∀ k ≥ 1: nV ≤ Ck, nE ≤ Ck, 2^{ck} ≤ number of edge states; reason: asymptotic notation with explicit uniform constants; k = 0 admits no network with O(0) nodes
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.5, p. 31

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Lemma 5.5** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 5.5, p. 31). For every `k ∈ ℕ` there is a network with `O(k)` nodes and
`O(k)` edges such that the function `λ ↦ x(λ)` mapping `λ > 0` to the Wardrop equilibrium in this
network has at least `2^{Ω(k)}` edge states.

**Formalization Note.** The network is a Section 5 network (`WellFormed`, one externality class)
with a single commodity and affine costs (`K = 0`), as in Section 5.1 ("even in the
single-commodity setting with affine cost functions", p. 31). `O(k)` and `2^{Ω(k)}` are made
explicit with constants `C, c > 0` chosen before `k` (uniform in `k`), for every `k ≥ 1`. The edge
states are those `(S(λ), ℓ(λ))` of equilibria at prices `λ > 0` (edge loads, hence edge states, do
not depend on the chosen equilibrium); their number is `Set.ncard` of that (finite) set. -/
theorem lemma_5_5 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ (N : PANetwork) (hN : N.WellFormed), N.nI = 1 ∧ N.K = 0 ∧
        (N.nV : ℝ) ≤ C * k ∧ (N.nE : ℝ) ≤ C * k ∧
        (2 : ℝ) ^ (c * k) ≤
          ({st | ∃ s : ℝ, 0 < s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s}.ncard : ℝ) := by sorry

end CarbonPricingTraffic
