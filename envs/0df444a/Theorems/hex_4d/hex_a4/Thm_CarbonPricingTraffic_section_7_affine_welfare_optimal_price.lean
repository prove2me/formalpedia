-- Prove2me | Theorems.hex_4d.hex_a4.Thm_CarbonPricingTraffic_section_7_affine_welfare_optimal_price
-- name    : CarbonPricingTraffic.section_7_affine_welfare_optimal_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:56:57.59577+00:00
-- url     : https://prove2.me/theorems/4da4dd2b-0d55-5864-903b-7e9a4d2096fd
-- title:
--   Non-separable affine travel times: the welfare-optimal carbon price is a breakpoint or the vertex $-w_1/(2w_2)$ of the social-cost parabola on its piece
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the carbon price that best trades off travel time against emissions can be found exactly. It is either one of finitely many breakpoints of the equilibrium curve, or the vertex of the convex social-cost parabola on one of its pieces. This makes precise the trade-off between emission benefit and travel-time cost discussed in the conclusion of the paper.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant externality factors, $G(x)=\sum_pg_px_p$, and $\kappa\in\mathbb R$ a damage weight (the social cost of one unit of emission, in time units). Let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$, and define the social cost
--   $$W(\lambda)=\sum_{p\in P}\tau_p\bigl(x(\lambda)\bigr)\,x_p(\lambda)+\kappa\,G\bigl(x(\lambda)\bigr).$$
--
--   There are breakpoints $0=t_0<\dots<t_n$ with $n\le2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$ and constant on $[t_n,\infty)$. Moreover, there is a price $\lambda_W\in[0,t_n]$ with
--   $$W(\lambda_W)\le W(\lambda)\qquad\text{for all }\lambda\ge0,$$
--   and one of the following holds.
--
--   1. $\lambda_W$ is one of the breakpoints $t_0,\dots,t_n$.
--   2. For some $k$, $t_{k-1}<\lambda_W<t_k$. On $[t_{k-1},t_k]$ the social cost is a quadratic $W(\lambda)=w_0+w_1\lambda+w_2\lambda^2$ with $w_2>0$, and
--   $$\lambda_W=-\frac{w_1}{2w_2}.$$
--
--   On each piece the social cost is a convex quadratic, because total travel time is. So the welfare-optimal price among all carbon prices is found by comparing $W$ at at most $2^{|P|}+1$ breakpoints and at the vertices of at most $2^{|P|}$ parabolas.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 7 (p. 39, trade-off between emission benefit and travel-time cost; p. 40, beyond separable piecewise-affine travel times); Section 6.2 (p. 36); Theorem 5.1 (p. 27).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: a welfare-optimal carbon price exists
and is a breakpoint of the equilibrium curve or the vertex of the welfare parabola on its piece**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 39: "This pattern suggests that moderate prices may capture a large part of the
available emission benefit while avoiding the largest travel-time costs"; Section 6.2, p. 36, total
emission and total travel time as functions of the price; Theorem 5.1, p. 27; Section 7, p. 40,
extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric), constant externality factors `g`, `G(x) = ∑_p g_p x_p`, and
a damage weight `κ ∈ ℝ`. Let `x(λ)` be the unique Wardrop equilibrium at price `λ` and
`W(λ) = ∑_p τ_p(x(λ)) x_p(λ) + κ G(x(λ))` the social cost (total travel time plus weighted
emission). Then `x` has breakpoints `0 = t_0 < … < t_n`, `n ≤ 2^|P|`, is affine on each
`[t_{k-1}, t_k]` and constant on `[t_n, ∞)`, and there is a price `λ_W ∈ [0, t_n]` minimizing `W`
over all `λ ≥ 0` such that either `λ_W` is a breakpoint, or `t_{k-1} < λ_W < t_k` for some `k`,
`W(λ) = w₀ + w₁ λ + w₂ λ²` on `[t_{k-1}, t_k]` with `w₂ > 0`, and `λ_W = −w₁ / (2 w₂)`. -/
theorem section_7_affine_welfare_optimal_price (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) (κ : ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let W : ℝ → ℝ := fun l => ∑ p, τ (xf l) p * xf l p + κ * N.G1 g0 (xf l)
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        ∃ lW : ℝ, 0 ≤ lW ∧ lW ≤ t (Fin.last n) ∧ (∀ l, 0 ≤ l → W lW ≤ W l) ∧
          ((∃ k : Fin (n + 1), lW = t k) ∨
            ∃ k : Fin n, t k.castSucc < lW ∧ lW < t k.succ ∧ ∃ w₀ w₁ w₂ : ℝ, 0 < w₂ ∧
              (∀ s ∈ Set.Icc (t k.castSucc) (t k.succ), W s = w₀ + w₁ * s + w₂ * s ^ 2) ∧
              lW = -w₁ / (2 * w₂)) := by sorry

end CarbonPricingTraffic
