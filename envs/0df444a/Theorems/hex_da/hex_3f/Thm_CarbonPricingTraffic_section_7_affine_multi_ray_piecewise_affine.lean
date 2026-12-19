-- Prove2me | Theorems.hex_da.hex_3f.Thm_CarbonPricingTraffic_section_7_affine_multi_ray_piecewise_affine
-- name    : CarbonPricingTraffic.section_7_affine_multi_ray_piecewise_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:38.318343+00:00
-- url     : https://prove2.me/theorems/da3fe69f-8411-50c1-bb2b-acd440441c35
-- title:
--   Non-separable affine travel times, several pollutants: along every price ray the equilibrium is continuous piecewise affine ($\le 2^{|P|}$ breakpoints)
-- statement:
--   For strictly monotone affine travel times and several pollutants priced separately, the equilibrium moves continuously and piecewise affinely along every straight line in the space of price vectors, with at most $2^{|P|}$ breakpoints. This is a one-parameter version of the structure of Theorem 5.1 for several externality classes and non-separable costs.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. It need not be symmetric. Let $J$ be a finite set of externality classes (pollutants) with constant factors $g_{p,j}$. For a price vector $\lambda\in\mathbb R^J$ the priced cost is
--   $$c^\lambda_p(x)=\tau_p(x)+\sum_{j\in J}\lambda_j g_{p,j}.$$
--   Fix a base price vector $\lambda^0\in\mathbb R^J$ and a direction $d\in\mathbb R^J$. Then:
--
--   1. for every $s\in\mathbb R$ there is exactly one Wardrop equilibrium $x(s)$ for the price vector $\lambda^0+s\,d$;
--   2. the map $s\mapsto x(s)$ is continuous on $[0,\infty)$, and there are breakpoints $0=t_0<t_1<\dots<t_n$ with $n\le2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$ and on $[t_n,\infty)$.
--
--   For instance, raising all pollutant prices proportionally ($\lambda^0=0$, $d$ the vector of relative prices), or raising one price with the others held fixed, moves the equilibrium along finitely many straight segments.
--
--   **Formalization Note.** The several classes are encoded by `Inst.constExt g`. The curve is expressed with the platform predicate `IsContPiecewiseAffine` from `Def_CarbonPricingTraffic_PiecewiseAffine`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: parametrized cost (p. 9); Theorem 5.1 (p. 27); Section 4.3 (p. 25); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times, several pollutants: along every ray of
price vectors the equilibrium is continuous piecewise affine with at most `2^|P|` breakpoints**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
the parametrized cost `c^λ_{i,p}(x) = τ_{i,p}(x) + ∑_j λ_j g_{i,p,j}`, p. 9; Theorem 5.1, p. 27, for
one externality class and separable piecewise-affine travel times; Section 4.3, p. 25, several
externality classes; Section 7, p. 40, extending the algorithms beyond separable piecewise-affine
travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A`
(`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric), and let `g_j` be constant
externality factors of the classes `j ∈ J`. Fix a base price vector `λ⁰ ∈ ℝ^J` and a direction
`d ∈ ℝ^J`. Then there is a map `s ↦ x(s)` such that `x(s)` is the unique Wardrop equilibrium at the
price vector `λ⁰ + s d` for every `s ∈ ℝ`, and `x` is continuous on `[0, ∞)` and piecewise affine
with breakpoints `0 = t_0 < … < t_n`, `n ≤ 2^|P|`. -/
theorem section_7_affine_multi_ray_piecewise_affine (N : Inst) {J : Type} [Fintype J] (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (g : J → N.Path → ℝ) (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (l0 d : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow,
      (∀ (s : ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g) (fun j => l0 j + s * d j) ↔ y = xf s) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ IsContPiecewiseAffine xf n := by sorry

end CarbonPricingTraffic
