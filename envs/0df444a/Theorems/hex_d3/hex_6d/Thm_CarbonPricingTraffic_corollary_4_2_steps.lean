-- Prove2me | Theorems.hex_d3.hex_6d.Thm_CarbonPricingTraffic_corollary_4_2_steps
-- name    : CarbonPricingTraffic.corollary_4_2_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:06.014409+00:00
-- url     : https://prove2.me/theorems/d36dfd53-551a-51b9-b857-c4a0f66e82ba
-- title:
--   Corollary 4.2 (proof): homogeneity degree $\kappa\ge1$ and $(1/\kappa,1-1/\kappa)$-smoothness
-- statement:
--   Let $X$ be a real vector space.
--
--   1. **Degree at least one.** Let $\Psi:X\to\mathbb R$ be convex on a set $S$ containing $0$ and $x$, with $\Psi(sx)=s^\kappa\Psi(x)$ for all $s>0$ (positive homogeneity of degree $\kappa$ along $x$), $\Psi(0)=0$ and $\Psi(x)>0$. Then
--   $$
--   \Bigl(\tfrac12\Bigr)^{\kappa}\Psi(x)=\Psi\bigl(\tfrac x2\bigr)\le\tfrac12\Psi(0)+\tfrac12\Psi(x),
--   $$
--   and consequently $\kappa\ge1$.
--   2. **Smoothness parameters.** Let $\kappa\ge1$, and suppose $\langle g(x),y\rangle\le\langle g(x),x\rangle+\Psi(y)-\Psi(x)$ (the gradient inequality of the convex potential $\Psi$ of $g$) and $\langle g(z),z\rangle=\kappa\Psi(z)$ for $z\in\{x,y\}$ (Euler's identity). Then
--   $$
--   \langle g(x),y\rangle\le\frac1\kappa\langle g(y),y\rangle+\Bigl(1-\frac1\kappa\Bigr)\langle g(x),x\rangle ,
--   $$
--   so $g$ is $(\alpha,\beta)$-smooth at $(x,y)$ with $\alpha=1/\kappa>0$, $\beta=1-1/\kappa\in[0,1)$ and $\alpha/(1-\beta)=1$.
--
--   In the proof of Corollary 4.2, statement 1, these two steps show that an externality with a homogeneous convex potential is smooth with ratio $\alpha/(1-\beta)=1$. Theorem 3.4 then makes every strictly feasible budget implementable without scaling.
--
--   **Formalization Note** Both parts are stated for abstract quantities: part 2 takes the inner products and potential values as real numbers satisfying the two displayed relations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 4.2, statement 1, p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **Two steps in the proof of Corollary 4.2, statement 1** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 22).
1. If `Ψ` is convex on `S ∋ 0, x`, positively homogeneous of degree `κ` along `x`
   (`Ψ(s x) = s^κ Ψ(x)` for `s > 0`), `Ψ(0) = 0` and `Ψ(x) > 0`, then
   `(1/2)^κ Ψ(x) = Ψ(x/2) ≤ Ψ(0)/2 + Ψ(x)/2`, hence `κ ≥ 1`.
2. If `⟨g(x), y⟩ ≤ ⟨g(x), x⟩ + Ψ(y) - Ψ(x)` and `⟨g(z), z⟩ = κ Ψ(z)` for `z = x, y` with `κ ≥ 1`,
   then `⟨g(x), y⟩ ≤ (1/κ) ⟨g(y), y⟩ + (1 - 1/κ) ⟨g(x), x⟩`, where `α = 1/κ > 0`,
   `β = 1 - 1/κ ∈ [0, 1)` and `α / (1 - β) = 1`. -/
theorem corollary_4_2_steps {X : Type} [AddCommGroup X] [Module ℝ X] :
    (∀ (Ψ : X → ℝ) (S : Set X) (κ : ℝ) (x : X), ConvexOn ℝ S Ψ → (0 : X) ∈ S → x ∈ S →
      (∀ s : ℝ, 0 < s → Ψ (s • x) = s ^ κ * Ψ x) → Ψ 0 = 0 → 0 < Ψ x →
      (1 / 2 : ℝ) ^ κ * Ψ x ≤ 1 / 2 * Ψ 0 + 1 / 2 * Ψ x ∧ 1 ≤ κ) ∧
    (∀ (κ gxy gxx gyy Ψx Ψy : ℝ), 1 ≤ κ → gxy ≤ gxx + Ψy - Ψx → gxx = κ * Ψx →
      gyy = κ * Ψy →
      gxy ≤ 1 / κ * gyy + (1 - 1 / κ) * gxx ∧ 0 < 1 / κ ∧ 0 ≤ 1 - 1 / κ ∧ 1 - 1 / κ < 1 ∧
        (1 / κ) / (1 - (1 - 1 / κ)) = 1) := by sorry

end CarbonPricingTraffic
