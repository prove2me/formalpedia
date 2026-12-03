-- Prove2me | Theorems.hex_ca.hex_23.Thm_RoughSurfaceScattering_incData_dipole_continuous
-- name    : RoughSurfaceScattering.incData_dipole_continuous
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T06:29:29.736151+00:00
-- url     : https://prove2.me/theorems/ca237430-42c5-52ef-a975-d26abde2b36b
-- title:
--   Continuity of dipole-source data in the source position (Hölder norms)
-- statement:
--   For $y_0\in D^+$, a direction $\nu$ and $0<\alpha<1$, the data $g(y)=(-\nabla_x\Phi_k(\cdot,y)\cdot\nu|_\Gamma,\ -\partial_n(\nabla_x\Phi_k(\cdot,y)\cdot\nu)|_\Gamma)$ satisfy: $g(y)-g(y_0)\in BC^{1,\alpha}\times BC^{0,\alpha}$ for $y\in D^+$, and the corresponding norm tends to $0$ as $y\to y_0$. The proof is as for point sources, using one more derivative of $\Phi_k$.
-- source:
--   Smoothness of Φ_k away from its pole on a BC^{1,1} curve; used in Sections 5-6 of C. Wu and J. Yang, arXiv:2406.06129v2 (continuous dependence of the incident data on the source).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- The incident data of a dipole source depend continuously on the source position in the
Hölder norms of `BC^{1,α}(Γ) × BC^{0,α}(Γ)`. -/
theorem incData_dipole_continuous (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (ν : R2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y0 : R2) (hy0 : y0 ∈ Dplus f) :
    (∀ y ∈ Dplus f,
      IsBC1AlphaGam f α (fun s => (incData f (dipoleSource k y ν)).1 s - (incData f (dipoleSource k y0 ν)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (incData f (dipoleSource k y ν)).2 s - (incData f (dipoleSource k y0 ν)).2 s)) ∧
    Tendsto (fun y => holderNorm1 f α
        (fun s => (incData f (dipoleSource k y ν)).1 s - (incData f (dipoleSource k y0 ν)).1 s) +
      holderNorm0 f α
        (fun s => (incData f (dipoleSource k y ν)).2 s - (incData f (dipoleSource k y0 ν)).2 s)) (𝓝 y0) (𝓝 0) := by
  sorry

end RoughSurfaceScattering
