-- Prove2me | Theorems.hex_7f.hex_99.Thm_CarbonPricingTraffic_section_7_affine_curve_constant_tail
-- name    : CarbonPricingTraffic.section_7_affine_curve_constant_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:32.20753+00:00
-- url     : https://prove2.me/theorems/7f99acc2-a9cc-5cf0-906a-7f03b36844f3
-- title:
--   Non-separable affine travel times: the equilibrium curve is constant after its last breakpoint, at a minimum-externality flow
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the equilibrium curve stops moving after its last breakpoint, and there it already achieves the smallest total externality of any feasible flow. Consequently, the last breakpoint is a price that implements every feasible budget. In the non-separable setting it plays the role of the price bounds $\hat\lambda+1$ (Corollary 3.1, Theorem 5.2) and $\lambda_{\max}$ (Theorem 5.1).
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. It need not be symmetric. Let $g$ be constant externality factors, of any sign, and let $G(x)=\sum_p g_p x_p$. Let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$. There are breakpoints $0=t_0<t_1<\dots<t_n$ with $n\le 2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$. Moreover:
--
--   1. the curve is constant after the last breakpoint: $x(\lambda)=x(t_n)$ for all $\lambda\ge t_n$;
--   2. this flow minimizes the total externality: $G(x(t_n))\le G(y)$ for every feasible flow $y$;
--   3. hence, for every feasible budget $B$ (i.e. $G(y)\le B$ for some feasible $y$) and every price $\lambda\ge t_n$, the equilibrium respects the budget, $G(x(\lambda))\le B$.
--
--   So the minimal implementing price of any feasible budget lies in $[0,t_n]$, and a search for it never has to look beyond the last breakpoint of the curve.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Corollary 3.1 (p. 13); proof of Theorem 5.1 (p. 30, λ_max); proof of Theorem 5.2 (p. 32, search interval); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the last piece of the equilibrium curve
is constant at a minimum-externality flow, so the last breakpoint implements every feasible budget**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
Corollary 3.1, p. 13, every feasible budget is implementable with a price in `[0, λ̂ + 1]`; proof of
Theorem 5.1, p. 30, `λ_max`, beyond which only paths with minimal externality are used; proof of
Theorem 5.2, p. 32, the initial search interval `[0, λ̂ + 1]`; Section 7, p. 40, extending the
algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with
a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric),
constant externality factors `g` (of any sign), and `G(x) = ∑_p g_p x_p`. Then the unique-equilibrium
curve `x(λ)` has breakpoints `0 = t_0 < … < t_n`, `n ≤ 2^|P|`, with `x` affine on each
`[t_{k-1}, t_k]`, and
1. `x(λ) = x(t_n)` for every `λ ≥ t_n`;
2. `G(x(t_n)) ≤ G(y)` for every feasible flow `y`;
3. for every feasible budget `B` (`G(y) ≤ B` for some feasible `y`) and every `λ ≥ t_n`,
   `G(x(λ)) ≤ B`. -/
theorem section_7_affine_curve_constant_tail (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        (∀ y ∈ N.feasible, N.G1 g0 (xf (t (Fin.last n))) ≤ N.G1 g0 y) ∧
        ∀ B : ℝ, (∃ y ∈ N.feasible, N.G1 g0 y ≤ B) →
          ∀ l, t (Fin.last n) ≤ l → N.G1 g0 (xf l) ≤ B := by sorry

end CarbonPricingTraffic
