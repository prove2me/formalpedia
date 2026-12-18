-- Prove2me | Theorems.hex_63.hex_6d.Thm_CarbonPricingTraffic_theorem_5_1_continuous_selection
-- name    : CarbonPricingTraffic.theorem_5_1_continuous_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:34.318881+00:00
-- url     : https://prove2.me/theorems/636d7e26-1fe3-55cd-8c0b-fbeba3401357
-- title:
--   Theorem 5.1 (first clause): a continuous piecewise affine equilibrium curve for any number of commodities
-- statement:
--   Consider a network $G=(V,E)$ with commodities $I$, where commodity $i$ routes demand $d_i>0$ from $s_i$ to $t_i$ along simple paths. Each edge $e$ has a separable cost $c^\lambda_e(x_e)=c^0_e(x_e)+\lambda g_e$, where $c^0_e$ is continuous, strictly increasing and piecewise affine with at most $K+1$ affine parts, and $g_e\ge0$ is the externality factor of $e$, as in equation (10). For a price $\lambda\ge0$, $WE(\lambda)$ denotes the set of Wardrop equilibria (path flows) for the costs $c^\lambda$. The commodity–edge flow of a path flow $x$ is $x_{i,e}=\sum_{p\in\mathcal P_i:\,e\in p}x_{i,p}$.
--
--   **Theorem 5.1 (first clause).** There is a function $\lambda\mapsto x(\lambda)\in\mathbb R^{I\times E}$ with the following properties.
--
--   1. For every $\lambda\ge0$, $x(\lambda)$ is the commodity–edge flow of a Wardrop equilibrium in $WE(\lambda)$.
--   2. $x$ is continuous on $[0,\infty)$ and piecewise affine, with breakpoints $0=\lambda_0<\lambda_1<\dots<\lambda_n$: it is affine on every $[\lambda_{k-1},\lambda_k]$ and on $[\lambda_n,\infty)$.
--   3. The number of breakpoints satisfies
--   $$
--   n\le 2\cdot 2^{|I||E|}(K+1)^{|E|}.
--   $$
--
--   This is the structural half of the paper's main algorithmic result in Section 5. It holds for any number of commodities, not only in the single-commodity setting. Together with the computation clause, it gives Theorem 5.1, the basis for computing the minimal carbon price that implements an emission budget (Theorem 5.2).
--
--   **Formalization Note.** Networks, costs and equilibria are those of `Def_CarbonPricingTraffic_PiecewiseAffine` (`WellFormed` collects the standing assumptions of Sections 2 and 5). `IsContPiecewiseAffine x n` asserts continuity on $[0,\infty)$ and affinity between $n+1$ strictly increasing knots starting at $0$, including the final ray. The explicit constant $2$ instantiates the $O(\cdot)$ of the paper.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, and Section 5.1

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.1, first clause** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, and its proof in Section 5.1). For any
number of commodities, there is a continuous, piecewise affine function `λ ↦ x(λ)` of
commodity–edge flows mapping every `λ ≥ 0` to (the commodity–edge flow of) a Wardrop equilibrium
in `WE(λ)`, with at most `2 · 2^{|I||E|}(K+1)^{|E|}` breakpoints. -/
theorem theorem_5_1_continuous_selection (N : PANetwork) (hN : N.WellFormed) :
    ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
      (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
      IsContPiecewiseAffine x n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by sorry

end CarbonPricingTraffic
