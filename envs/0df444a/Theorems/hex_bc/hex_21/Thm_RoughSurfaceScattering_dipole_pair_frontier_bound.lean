-- Prove2me | Theorems.hex_bc.hex_21.Thm_RoughSurfaceScattering_dipole_pair_frontier_bound
-- name    : RoughSurfaceScattering.dipole_pair_frontier_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:16:19.811507+00:00
-- url     : https://prove2.me/theorems/bc218f15-ab2b-5c13-92f3-690d7b841898
-- title:
--   The reflected dipole pair is bounded on the boundary of D0
-- statement:
--   Let $f\in BC^{1,1}\cap C^{2,\lambda}$ ($0<\lambda\le1$), $x_0=(s_0,f(s_0))\in\Gamma$ with unit normal $n_0=n(x_0)$. There is $\delta_0>0$ such that for every $0<\delta<\delta_0$ and every bounded $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-$, there is $M$ with
--   $$\big|\nabla_y\Phi_0(y,x_j)\cdot n_0+\nabla_y\Phi_0(y,y_j)\cdot n_0\big|\le M\qquad(y\in\partial D_0,\ j\ge1),$$
--   where $x_j=x_0-\tfrac{\delta}{j}n_0$, $y_j=x_0+\tfrac{\delta}{j}n_0$ and $\Phi_0(x,y)=\frac1{2\pi}\log\frac1{|x-y|}$.
--   *Proof sketch.* Write $\varepsilon=\delta/j$ and $h=(y-x_0)\cdot n_0$, $t=|(y-x_0)\cdot\tau_0|$. The sum equals $-\frac{1}{2\pi}\Big[\frac{h+\varepsilon}{t^2+(h+\varepsilon)^2}+\frac{h-\varepsilon}{t^2+(h-\varepsilon)^2}\Big]$, whose numerator over the common denominator is $2h(t^2+h^2-\varepsilon^2)$. Near $x_0$, $\partial D_0$ coincides with $\Gamma$ and $|h|\le c\,t^2$ by the $C^2$ regularity, so the sum is $O(1)$. Away from $B_{2\delta}(x_0)$ both dipoles are bounded by $(2\pi\delta)^{-1}$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (boundedness of v_j): cancellation of the reflected dipole pair at x_j, y_j on the C^{2,lambda} interface.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 5.3 (proof): the reflected dipole pair `∇Φ₀(·,x_j)·n₀ + ∇Φ₀(·,y_j)·n₀`, with
`x_j = x₀ - (δ/j)n₀`, `y_j = x₀ + (δ/j)n₀` symmetric about `Γ` at `x₀ = (s₀, f(s₀))`, is bounded on
`∂D₀` uniformly in `j`: the leading singular parts cancel on the tangent line, and the curvature
correction is `O(1)`. -/
theorem dipole_pair_frontier_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ M : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ y ∈ frontier D0,
            ‖dipoleSource 0 (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0) y +
              dipoleSource 0 (gpt f s0 + (δ / (j : ℝ)) • normal f s0) (normal f s0) y‖ ≤ M := by
  sorry

end RoughSurfaceScattering
