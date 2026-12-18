-- Prove2me | Theorems.hex_a9.hex_b7.Thm_CarbonPricingTraffic_equilibrium_loads_curve
-- name    : CarbonPricingTraffic.equilibrium_loads_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:14.51812+00:00
-- url     : https://prove2.me/theorems/a9b75e9d-6d17-5c51-a7d9-0f423857b8b9
-- title:
--   Equilibrium edge loads form a continuous piecewise affine curve (Theorem 5.1, loads)
-- statement:
--   Let $G=(V,E)$ be a Section 5 network: commodities $i\in I$ with demands $d_i>0$, separable, continuous, strictly increasing travel times $\tau_e$ that are piecewise affine with at most $K+1$ parts, and edge charges $g_e\ge0$. Let $WE(\lambda)$ be the set of Wardrop equilibria for the priced costs $c^\lambda_e(x_e)=\tau_e(x_e)+\lambda g_e$. All equilibria at a fixed price have the same edge loads.
--
--   **Claim.** Let $\ell:[0,\infty)\to\mathbb R^E$ be such that, for every $\lambda\ge0$, $\ell(\lambda)$ is the edge-load vector of some $x\in WE(\lambda)$. Then $\lambda\mapsto\ell(\lambda)$ is continuous on $[0,\infty)$, and there are knots
--   $$
--   0=t_0<t_1<\dots<t_n,\qquad n\le 2\cdot 2^{|I||E|}(K+1)^{|E|},
--   $$
--   such that $\ell$ is affine on every segment $[t_k,t_{k+1}]$ and on the last ray $[t_n,\infty)$.
--
--   This is Theorem 5.1 for the edge-load curve $\lambda\mapsto(x_e(\lambda))_{e\in E}$, with the breakpoint bound $O\big(2^{|I||E|}(K+1)^{|E|}\big)$ made explicit. For a single commodity the edge loads are the commodity–edge flows, so this gives the first clause of Theorem 5.1 in that case.
--
--   **Formalization Note.** `IsContPiecewiseAffine ℓ n` is the platform's notion: continuity on $[0,\infty)$ together with knots $t_0=0<\dots<t_n$ and affinity on each $[t_k,t_{k+1}]$ and on $[t_n,\infty)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, and its proof, pp. 30-31 ('The resulting function is then continuous and piecewise affine'; 'at most O(2^{|I||E|}(K+1)^{|E|}) many function parts')

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- Theorem 5.1 at the level of edge loads (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, and its proof, pp. 30-31).
If `ℓ(λ)` is the edge-load vector of some equilibrium in `WE(λ)` for every `λ ≥ 0`, then
`λ ↦ ℓ(λ)` is continuous and piecewise affine on `[0, ∞)` with
`n ≤ 2 · 2^{|I||E|}(K+1)^{|E|}` breakpoints. -/
theorem equilibrium_loads_curve (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ∃ n : ℕ, IsContPiecewiseAffine ℓ n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by sorry

end CarbonPricingTraffic
