-- Prove2me | Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
-- name    : RoughSurfaceScattering.helmholtz_gradient_estimate
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T15:42:25.205082+00:00
-- url     : https://prove2.me/theorems/53e2c88b-bc11-5f32-ad5a-1d4edf76da41
-- title:
--   Interior gradient estimate for the Helmholtz equation in $\mathbb R^2$
-- statement:
--   Let $k\in\mathbb R$ and $r>0$. There is a constant $C=C(k,r)$ with the following property. Let $V\subseteq\mathbb R^2$ be open and $w\in C^2(V;\mathbb C)$ solve the Helmholtz equation $\Delta w+k^2w=0$ in $V$. If $\overline{B(x,r)}\subseteq V$ and $|w|\le M$ on $\overline{B(x,r)}$, then
--   $$|\nabla w(x)|\;\le\;C\,M .$$
--
--   So a bounded Helmholtz solution has its gradient controlled by its sup norm at every point with distance at least $r$ from the boundary, with a constant independent of the solution and the domain. This is the standard interior estimate. It is used to upgrade $L^\infty$ bounds on scattered fields to $C^1$ bounds away from the boundary.
--
--   *Formalization note.* $\nabla w(x)$ is the real Fréchet derivative `fderiv ℝ w x` with its operator norm, and `IsHelmholtzOn V k w` is the pointwise Helmholtz equation on $V$.
-- source:
--   Standard interior estimate for elliptic equations, e.g. D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Springer (2001), Sec. 2.7 / Thm 3.9 (here for $\Delta+k^2$ via the radial mean value identity); used in C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_gradient_estimate (k r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V →
      IsHelmholtzOn V k w → ∀ (x : R2) (M : ℝ), Metric.closedBall x r ⊆ V →
        (∀ y ∈ Metric.closedBall x r, ‖w y‖ ≤ M) → ‖fderiv ℝ w x‖ ≤ C * M := by
  sorry

end RoughSurfaceScattering
