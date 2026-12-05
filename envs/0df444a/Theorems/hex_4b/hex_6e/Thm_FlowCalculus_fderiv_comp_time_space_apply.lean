-- Prove2me | Theorems.hex_4b.hex_6e.Thm_FlowCalculus_fderiv_comp_time_space_apply
-- name    : FlowCalculus.fderiv_comp_time_space_apply
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:32.39943+00:00
-- url     : https://prove2.me/theorems/4b6ecf03-000f-5f3d-a6b4-3e1015ade8ef
-- title:
--   Chain rule for a family of maps evaluated at a variable time and point
-- statement:
--   Let $X$ and $E$ be real normed spaces, let $\Phi:\mathbb{R}\times E\to E$, $(t,y)\mapsto\Phi_t(y)$, and let $f:X\to\mathbb{R}$ and $g:X\to E$. Suppose $f$ and $g$ are differentiable at $x$ and $\Phi$ is differentiable at $(f(x),g(x))$. Then for every $w\in X$
--   $$D\big(y\mapsto\Phi_{f(y)}(g(y))\big)(x)\,w=\big(Df(x)\,w\big)\,\partial_t\Phi_{f(x)}(g(x))+D\Phi_{f(x)}(g(x))\big(Dg(x)\,w\big),$$
--   where $\partial_t\Phi_{t}(y)$ is the derivative of $s\mapsto\Phi_s(y)$ at $s=t$ and $D\Phi_t(y)$ is the derivative of $\Phi_t$ at $y$.
--
--   This is the chain rule for evaluating a family of maps (for instance a flow) at a variable time and a variable point, split into its time part and its space part. It is used when a map is pushed along a flow by a variable amount.
--
--   **Formalization Note** $\Phi$ is a function `Φ : ℝ → E → E`; its differentiability is that of the uncurried map on `ℝ × E`. The time derivative is `deriv (fun s => Φ s (g x)) (f x)`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2; H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-- Chain rule for evaluating a time-dependent family of maps at a variable time and point: if
`(t, y) ↦ Φ t y` is differentiable at `(f x, g x)` and `f`, `g` are differentiable at `x`, then
the derivative of `x ↦ Φ (f x) (g x)` in the direction `w` is
`Df(x) w • ∂ₜΦ(f x, g x) + D_yΦ_{f x}(g x) (Dg(x) w)`. -/
theorem FlowCalculus.fderiv_comp_time_space_apply {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → E → E) (f : X → ℝ) (g : X → E) (x : X)
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) (f x, g x))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : X) :
    fderiv ℝ (fun y => Φ (f y) (g y)) x w =
      fderiv ℝ f x w • deriv (fun s => Φ s (g x)) (f x) +
        fderiv ℝ (Φ (f x)) (g x) (fderiv ℝ g x w) := by
  sorry
