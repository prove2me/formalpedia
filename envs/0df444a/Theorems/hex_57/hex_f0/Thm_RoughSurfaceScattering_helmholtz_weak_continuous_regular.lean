-- Prove2me | Theorems.hex_57.hex_f0.Thm_RoughSurfaceScattering_helmholtz_weak_continuous_regular
-- name    : RoughSurfaceScattering.helmholtz_weak_continuous_regular
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:01:49.63096+00:00
-- url     : https://prove2.me/theorems/57f017e3-4c69-57aa-b90d-860f31898076
-- title:
--   Continuous distributional solutions of the Helmholtz equation are classical C^2 solutions (elliptic regularity)
-- statement:
--   Let $U\subseteq\mathbb R^2$ be open and $k\in\mathbb R$, and let $u:\mathbb R^2\to\mathbb C$ be continuous on $U$. Suppose $\int u\,(\Delta\varphi+k^2\varphi)\,dx=0$ for every smooth, compactly supported $\varphi$ with $\operatorname{supp}\varphi\subseteq U$. Then $u$ is $C^2$ on $U$ and is a classical solution: $\Delta u+k^2u=0$ pointwise in $U$.
--
--   This is the regularity half of the Weyl lemma. Combined with `helmholtz_analytic` (classical $C^2$ solutions are real analytic, already Proved), it gives `helmholtz_weak_continuous_analytic`.
--
--   *Proof sketch.*
--   1. Fix a disc $B\Subset U$ and a cutoff $\chi\in C_c^\infty(U)$ with $\chi=1$ near $\bar B$. Then $(\Delta+k^2)(\chi u)=g$ as distributions, where $g$ is supported in $\{\nabla\chi\neq0\}$, which lies away from $B$.
--   2. Convolving with the fundamental solution gives $\chi u=\Phi_k*g$ up to a solution of the homogeneous equation. Since $\Phi_k$ is smooth away from the origin and $g$ vanishes near $\bar B$, $\Phi_k*g$ is $C^\infty$ on $B$.
--   3. Hence $u$ is $C^\infty$ on $B$, by the hypoellipticity of the elliptic operator $\Delta+k^2$ (Folland 6.33).
--   4. Integrating by parts against test functions, the weak equation becomes the classical one: $(\Delta u+k^2u)$ integrates to zero against every test function, hence vanishes, by the fundamental lemma of the calculus of variations.
-- source:
--   G. B. Folland, Introduction to Partial Differential Equations, 2nd ed., Thm. (6.33) and Cor. (6.34) (elliptic regularity for constant-coefficient operators: distributional solutions of Lu = 0 are C^infinity); L. Hörmander, The Analysis of Linear Partial Differential Operators I, Thm. 4.4.1 (hypoellipticity via fundamental solutions); D. Gilbarg and N. S. Trudinger, Elliptic PDE of Second Order, Thm. 8.10 (interior regularity).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_weak_continuous_regular (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0) :
    ContDiffOn ℝ 2 u U ∧ IsHelmholtzOn U k u := by
  sorry

end RoughSurfaceScattering
