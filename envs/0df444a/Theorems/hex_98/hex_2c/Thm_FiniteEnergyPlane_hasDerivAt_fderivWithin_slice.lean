-- Prove2me | Theorems.hex_98.hex_2c.Thm_FiniteEnergyPlane_hasDerivAt_fderivWithin_slice
-- name    : FiniteEnergyPlane.hasDerivAt_fderivWithin_slice
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T08:49:40.229946+00:00
-- url     : https://prove2.me/theorems/982c9ec9-915d-5237-8618-8d0354287ce3
-- title:
--   Exchanging a parameter derivative with the space derivative on a convex set, boundary included
-- statement:
--   Let $V$ be a real normed space, $X$ a real Banach space, $I\subseteq\mathbb{R}$ open and $S\subseteq V$ convex with nonempty interior. Let $f,g:\mathbb{R}\times V\to X$ be such that
--
--   * for every $\tau\in I$ the maps $f(\tau,\cdot)$ and $g(\tau,\cdot)$ are differentiable on $S$;
--   * $g$ and $(\tau,x)\mapsto D_xg(\tau,x)$ are continuous on $I\times S$;
--   * $\partial_\tau f(\tau,x)=g(\tau,x)$ for every $(\tau,x)\in I\times S$.
--
--   Then for every $(\tau,x)\in I\times S$ the map $\tau\mapsto D_xf(\tau,x)$ is differentiable at $\tau$ and
--   $$\partial_\tau D_xf(\tau,x)=D_xg(\tau,x).$$
--
--   Role: mixed derivatives of one-parameter families of maps on a closed convex domain, boundary points included; no joint second-order regularity of $f$ is assumed.
--
--   **Formalization Note** $D_x$ is `fderivWithin ℝ · S`, so at boundary points of $S$ it is the derivative within $S$; $\partial_\tau$ is `HasDerivAt`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Exchange of a parameter derivative and a space derivative up to the boundary of a convex set.
Let `I ⊆ ℝ` be open, `S ⊆ V` convex with nonempty interior, and `f, g : ℝ × V → X` with `X` complete. If
all slices of `f` and `g` are differentiable on `S`, `g` and its slice derivative are continuous on
`I × S`, and `∂f/∂τ = g` on `I × S`, then the slice derivative of `f` within `S` is differentiable in
`τ`, with derivative the slice derivative of `g`. -/
theorem hasDerivAt_fderivWithin_slice {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {I : Set ℝ} (hI : IsOpen I)
    {S : Set V} (hS : Convex ℝ S) (hS' : (interior S).Nonempty) (f g : ℝ × V → X)
    (hf : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => f (τ, x)) S)
    (hg : ∀ τ ∈ I, DifferentiableOn ℝ (fun x => g (τ, x)) S)
    (hgc : ContinuousOn g (I ×ˢ S))
    (hg' : ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun x => g (p.1, x)) S p.2) (I ×ˢ S))
    (hfg : ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => f (τ, p.2)) (g p) p.1) :
    ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => fderivWithin ℝ (fun x => f (τ, x)) S p.2)
      (fderivWithin ℝ (fun x => g (p.1, x)) S p.2) p.1 := by
  sorry

end FiniteEnergyPlane
