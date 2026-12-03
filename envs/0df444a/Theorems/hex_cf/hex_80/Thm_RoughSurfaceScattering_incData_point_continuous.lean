-- Prove2me | Theorems.hex_cf.hex_80.Thm_RoughSurfaceScattering_incData_point_continuous
-- name    : RoughSurfaceScattering.incData_point_continuous
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T06:29:30.419783+00:00
-- url     : https://prove2.me/theorems/cf8047c6-b196-578b-ae1e-7328e90f57d5
-- title:
--   Continuity of point-source data in the source position (Hölder norms)
-- statement:
--   For $y_0\in D^+$ and $0<\alpha<1$, write $g(y)=(-\Phi_k(\cdot,y)|_\Gamma,\ -\partial_n\Phi_k(\cdot,y)|_\Gamma)$. Then $g(y)-g(y_0)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ for $y\in D^+$, and
--   $$\|g_1(y)-g_1(y_0)\|_{1,\alpha,\Gamma}+\|g_2(y)-g_2(y_0)\|_{0,\alpha,\Gamma}\to0\qquad(y\to y_0).$$
--   *Proof idea.* For $y$ near $y_0$ the source stays at positive distance from $\Gamma$. $\Phi_k$ and its derivatives up to order 3 are then uniformly continuous in $y$, uniformly for $x\in\Gamma$, and decay with $x$. Since $\Gamma\in BC^{1,1}$, this controls the sup norms and the Hölder seminorms of the surface gradient and of the normal derivative.
-- source:
--   Smoothness of Φ_k away from its pole on a BC^{1,1} curve; used in Sections 5-6 of C. Wu and J. Yang, arXiv:2406.06129v2 (continuous dependence of the incident data on the source).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- The incident data of a point source depend continuously on the source position in the
Hölder norms of `BC^{1,α}(Γ) × BC^{0,α}(Γ)`. -/
theorem incData_point_continuous (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y0 : R2) (hy0 : y0 ∈ Dplus f) :
    (∀ y ∈ Dplus f,
      IsBC1AlphaGam f α (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s)) ∧
    Tendsto (fun y => holderNorm1 f α
        (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) +
      holderNorm0 f α
        (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s)) (𝓝 y0) (𝓝 0) := by
  sorry

end RoughSurfaceScattering
