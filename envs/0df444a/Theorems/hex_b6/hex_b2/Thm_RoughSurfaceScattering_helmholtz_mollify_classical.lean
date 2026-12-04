-- Prove2me | Theorems.hex_b6.hex_b2.Thm_RoughSurfaceScattering_helmholtz_mollify_classical
-- name    : RoughSurfaceScattering.helmholtz_mollify_classical
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:20:39.096482+00:00
-- url     : https://prove2.me/theorems/b6b2ef2a-fd80-564c-aaea-85af954ac49b
-- title:
--   Mollification of a continuous weak Helmholtz solution is a classical solution
-- statement:
--   Let $U\subseteq\mathbb R^2$ be open and $u$ continuous on $U$. Suppose $u$ is a weak solution of $\Delta u+k^2u=0$, that is, $\int u\,(\Delta\varphi+k^2\varphi)=0$ for every smooth $\varphi$ with compact support in $U$. Let $\rho$ be a normalised smooth bump function centred at $0$ with outer radius $r$, and set
--   $$w(x)=\int\rho(y)\,u(x-y)\,dy=\int\rho(x-z)\,u(z)\,dz .$$
--   Then $w$ is $C^2$ (indeed $C^\infty$) on $V_r=\{x:\overline B(x,r)\subseteq U\}$ and solves $\Delta w+k^2w=0$ classically there.
--
--   *Proof sketch.*
--   1. For $x\in V_r$, the integrand involves only values of $u$ on the compact set $\overline B(x,r)\subseteq U$, where $u$ is bounded. Differentiation under the integral puts every derivative on $\rho$:
--   $$\partial^\alpha w(x)=\int\partial^\alpha\rho(x-z)\,u(z)\,dz.$$
--      This gives smoothness on the open set $V_r$.
--   2. Hence
--   $$\Delta w(x)+k^2w(x)=\int u(z)\,(\Delta_z+k^2)\big[\rho(x-z)\big]\,dz.$$
--   3. The test function $\varphi_x(z)=\rho(x-z)$ is smooth, with support $\overline B(x,r)\subseteq U$, so the weak equation gives $0$.
-- source:
--   G. B. Folland, Introduction to Partial Differential Equations, 2nd ed., Section 0.C (mollifiers) and proof of Theorem 6.33 (Weyl's lemma); L. Hormander, The Analysis of Linear Partial Differential Operators I, Thm. 4.1.1 (differentiation of convolutions with test functions).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_mollify_classical (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0)
    (ρ : ContDiffBump (0 : R2)) :
    ContDiffOn ℝ 2 (fun x => ∫ y, (ρ.normed volume y : ℂ) * u (x - y))
        {x | Metric.closedBall x ρ.rOut ⊆ U} ∧
      IsHelmholtzOn {x | Metric.closedBall x ρ.rOut ⊆ U} k
        (fun x => ∫ y, (ρ.normed volume y : ℂ) * u (x - y)) := by
  sorry

end RoughSurfaceScattering
