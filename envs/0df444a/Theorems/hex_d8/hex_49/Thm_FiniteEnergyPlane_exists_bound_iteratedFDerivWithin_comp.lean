-- Prove2me | Theorems.hex_d8.hex_49.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_comp
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:28:59.202747+00:00
-- url     : https://prove2.me/theorems/d849341d-7f7b-53c1-8fbe-ef757c08b3b2
-- title:
--   Uniform bound for the derivatives of a composition on sets of unique differentiability
-- statement:
--   Let $X,Y,Z$ be real normed spaces, $m\in\mathbb{N}$ and $M_1,M_2\in\mathbb{R}$. There is a constant $M$, depending only on these data, with the following property. Let $s\subseteq X$ and $t\subseteq Y$ be sets of unique differentiability, $g:Y\to Z$ of class $C^m$ on $t$ and $f:X\to Y$ of class $C^m$ on $s$ with $f(s)\subseteq t$. If $x\in s$ satisfies $\|D^ig(f(x))\|\le M_1$ and $\|D^if(x)\|\le M_2$ for all $i\le m$, then
--   $$\|D^m(g\circ f)(x)\|\le M .$$
--
--   Role: transfers uniform $C^m$ bounds for families of maps through compositions, for instance changes of coordinates up to the boundary.
--
--   **Formalization Note** All derivatives are `iteratedFDerivWithin` along $s$ and $t$. The constant is chosen before the maps, the sets and the point.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform bound for the `m`-th derivative of a composition. For every `m`, `M₁`, `M₂` there is a constant `M`
such that, whenever `g` is `Cᵐ` on `t`, `f` is `Cᵐ` on `s` with `f(s) ⊆ t` (`s`, `t` of unique differentiability), and
at a point `x ∈ s` the derivatives of order `≤ m` of `g` at `f x` are bounded by `M₁` and those of `f` at `x` by `M₂`,
the `m`-th derivative of `g ∘ f` at `x` is bounded by `M`. -/
theorem exists_bound_iteratedFDerivWithin_comp {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (m : ℕ) (M₁ M₂ : ℝ) :
    ∃ M : ℝ, ∀ (g : Y → Z) (f : X → Y) (s : Set X) (t : Set Y), UniqueDiffOn ℝ s →
      UniqueDiffOn ℝ t → ContDiffOn ℝ m g t → ContDiffOn ℝ m f s → Set.MapsTo f s t → ∀ x ∈ s,
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ M₁) →
      (∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ M₂) →
      ‖iteratedFDerivWithin ℝ m (fun y => g (f y)) s x‖ ≤ M := by
  sorry

end FiniteEnergyPlane
