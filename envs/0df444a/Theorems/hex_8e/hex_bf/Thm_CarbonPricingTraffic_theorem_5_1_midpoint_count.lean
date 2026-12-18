-- Prove2me | Theorems.hex_8e.hex_bf.Thm_CarbonPricingTraffic_theorem_5_1_midpoint_count
-- name    : CarbonPricingTraffic.theorem_5_1_midpoint_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:14.420317+00:00
-- url     : https://prove2.me/theorems/8ebfb290-621f-5961-acb2-5a669da07993
-- title:
--   Theorem 5.1 (proof): each sampled midpoint yields a new edge state
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times, with $|I|$ commodities, $|E|$ edges and $K+1$ cost parts per edge. For an equilibrium $x\in WE(\lambda)$, let $\mathcal S(\lambda)=(S(\lambda),\ell(\lambda))$ be its edge state (active support and active parts), and let $\Lambda(\mathcal S)$ be the state interval of an edge state $\mathcal S$.
--
--   Let $\lambda_0,\dots,\lambda_{m-1}\ge0$ be prices with equilibria $x_j\in WE(\lambda_j)$, sampled so that each $\lambda_j$ lies outside the state intervals of all earlier samples:
--
--   $$\lambda_j\notin\Lambda\big(\mathcal S(\lambda_k)\big)\qquad\text{for all }k<j .$$
--
--   Then the edge states $\mathcal S(\lambda_0),\dots,\mathcal S(\lambda_{m-1})$ are pairwise distinct, and
--
--   $$m\le 2^{|I||E|}\,(K+1)^{|E|}.$$
--
--   This is the termination argument in the proof of Theorem 5.1. Each midpoint sampled by the covering procedure lies outside all previously computed intervals and therefore yields a new edge state, so the procedure performs at most as many midpoint steps as there are edge states.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1 (p. 31)

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **Theorem 5.1, counting the midpoint steps** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.1, p. 31: "Each sampled
midpoint therefore lies outside all previously computed intervals and yields a new edge state.
After at most as many midpoint steps as there are feasible edge states, the computed intervals
cover `[0, λ_max]`"). Let prices `λ_0, …, λ_{m−1} ≥ 0` with equilibria `x_j ∈ WE(λ_j)` be sampled
so that every `λ_j` lies outside the state intervals `Λ(S(λ_k), ℓ(λ_k))` of all earlier samples
`k < j`. Then the sampled edge states are pairwise distinct, and
`m ≤ 2^{|I||E|} (K+1)^{|E|}`. -/
theorem theorem_5_1_midpoint_count (N : PANetwork) (hN : N.WellFormed) (m : ℕ) (t : Fin m → ℝ)
    (ht : ∀ j, 0 ≤ t j) (x : Fin m → N.PFlow) (hx : ∀ j, x j ∈ N.WEq hN (t j))
    (hnew : ∀ j k : Fin m, k < j →
      t j ∉ N.stateInterval hN (N.activeSupport (x k) (t k)) (N.activeParts (x k))) :
    Function.Injective (fun j => N.edgeState (x j) (t j)) ∧
      m ≤ 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE := by sorry

end CarbonPricingTraffic
