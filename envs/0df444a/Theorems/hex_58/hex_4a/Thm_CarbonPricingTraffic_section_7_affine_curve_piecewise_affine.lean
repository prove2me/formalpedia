-- Prove2me | Theorems.hex_58.hex_4a.Thm_CarbonPricingTraffic_section_7_affine_curve_piecewise_affine
-- name    : CarbonPricingTraffic.section_7_affine_curve_piecewise_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:56:58.574127+00:00
-- url     : https://prove2.me/theorems/584aa924-fcca-5673-b750-fc6d905221df
-- title:
--   Non-separable affine travel times: the equilibrium curve is continuous piecewise affine with at most $2\cdot 2^{|P|}$ breakpoints
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the equilibrium flow is a continuous, piecewise affine function of the carbon price with an explicit bound on the number of pieces. This is the non-separable counterpart of the structural part of Theorem 5.1.
--
--   Let $P$ be the set of commodity–path pairs. Let the travel times be affine,
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p ,$$
--   where the matrix $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z\in\mathbb R^{P}$. The matrix $A$ need not be symmetric. Let $g\in\mathbb R^{P}$ be constant externality factors of a single externality class. The priced cost at price $\lambda$ is $c^\lambda_p(x)=\tau_p(x)+\lambda g_p$. Then:
--
--   1. for every price $\lambda\in\mathbb R$ there is exactly one Wardrop equilibrium $x(\lambda)$;
--   2. the map $\lambda\mapsto x(\lambda)$ is continuous on $[0,\infty)$, and it is piecewise affine. There are breakpoints
--   $$0=t_0<t_1<\dots<t_n,\qquad n\le 2\cdot 2^{|P|},$$
--   such that $x$ is affine on each interval $[t_{k-1},t_k]$, $k=1,\dots,n$, and on the half-line $[t_n,\infty)$.
--
--   The theorem gives exact parametric equilibrium computation beyond the separable setting of Theorem 5.1. Between consecutive breakpoints, the equilibrium path, and hence every quantity that depends linearly on the flow (total emissions, edge loads), moves along a straight line. The breakpoint bound depends only on the number of paths.
--
--   **Formalization Note.** The curve is expressed with the platform predicate `IsContPiecewiseAffine` from the definition file `Def_CarbonPricingTraffic_PiecewiseAffine`. That predicate asks for continuity on $[0,\infty)$, a strictly increasing breakpoint vector starting at $0$, and affinity on each closed piece and on the last half-line.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.1 (p. 27); Section 7 (p. 40), extending the algorithms beyond separable piecewise-affine travel times.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the equilibrium curve is continuous
and piecewise affine with at most `2 · 2^|P|` breakpoints** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27: "a continuous,
piecewise affine function `λ ↦ x(λ)`", there for separable piecewise-affine travel times; Section 7,
p. 40, extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric) and constant externality factors `g`. Then the map
`λ ↦ x(λ)` sending each price to its unique Wardrop equilibrium is continuous on `[0, ∞)` and
piecewise affine: there are breakpoints `0 = t_0 < t_1 < … < t_n` with `n ≤ 2 · 2^|P|` such that
`x` is affine on each `[t_{k-1}, t_k]` and on `[t_n, ∞)`. -/
theorem section_7_affine_curve_piecewise_affine (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ IsContPiecewiseAffine xf n := by sorry

end CarbonPricingTraffic
