-- Prove2me | Theorems.hex_54.hex_a7.Thm_CarbonPricingTraffic_theorem_5_1_single_commodity
-- name    : CarbonPricingTraffic.theorem_5_1_single_commodity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:57.839904+00:00
-- url     : https://prove2.me/theorems/54a722b9-cb52-5681-b8e4-3e399d576a03
-- title:
--   Theorem 5.1 (first clause) for a single commodity
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with a **single commodity** ($|I|=1$) of demand $d>0$, separable, continuous, strictly increasing travel times $\tau_e$ that are piecewise affine with at most $K+1$ parts, and edge charges $g_e\ge0$. Let $WE(\lambda)$ be the set of Wardrop equilibria for the priced costs $c^\lambda_e(x_e)=\tau_e(x_e)+\lambda g_e$.
--
--   **Claim.** There is a function $\lambda\mapsto x(\lambda)\in\mathbb R^{I\times E}$ with the following properties.
--
--   1. For every $\lambda\ge0$, $x(\lambda)$ is the commodity–edge flow of some Wardrop equilibrium in $WE(\lambda)$.
--   2. $x$ is continuous on $[0,\infty)$.
--   3. $x$ is piecewise affine: there are knots $0=t_0<t_1<\dots<t_n$ such that $x$ is affine on every $[t_k,t_{k+1}]$ and on $[t_n,\infty)$.
--   4. The number of breakpoints satisfies
--   $$
--   n\;\le\;2\cdot 2^{|I||E|}(K+1)^{|E|}.
--   $$
--
--   This is the first clause of Theorem 5.1, with an explicit constant, in the single-commodity setting of Section 5.1. With one commodity the commodity–edge flow coincides with the edge loads, which are unique, continuous and piecewise affine in the price.
--
--   **Formalization Note.** `IsContPiecewiseAffine x n` is the platform's notion used in the statement of Theorem 5.1. `ceFlow y` is the commodity–edge flow $x_{i,e}=\sum_{p\ni e}y_{i,p}$ of a path flow $y$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27 (first clause), specialised to |I| = 1 as in Section 5.1, p. 31

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- Theorem 5.1, first clause, for a single commodity (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27; Section 5.1, p. 31,
considers "the single-commodity setting (|I| = 1)"). If `|I| = 1`, there is a continuous, piecewise
affine function `λ ↦ x(λ)` of commodity–edge flows mapping every `λ ≥ 0` to (the commodity–edge flow
of) a Wardrop equilibrium in `WE(λ)`, with at most `2 · 2^{|I||E|}(K+1)^{|E|}` breakpoints. -/
theorem theorem_5_1_single_commodity (N : PANetwork) (hN : N.WellFormed) (h1 : N.nI = 1) :
    ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
      (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
      IsContPiecewiseAffine x n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by sorry

end CarbonPricingTraffic
