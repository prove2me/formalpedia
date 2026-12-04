-- Prove2me | Theorems.hex_c0.hex_76.Thm_RoughSurfaceScattering_helmholtz_mollify_classical_gen
-- name    : RoughSurfaceScattering.helmholtz_mollify_classical_gen
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:38:14.857726+00:00
-- url     : https://prove2.me/theorems/c076bad1-ca8f-58b2-983a-eeb15b418ba4
-- title:
--   Mollification with any smooth compactly supported kernel of a continuous weak Helmholtz solution is classical
-- statement:
--   Let $U\subseteq\mathbb R^2$ be open and $u$ continuous on $U$ with $\int u\,(\Delta\varphi+k^2\varphi)=0$ for every smooth $\varphi$ compactly supported in $U$. Let $\rho\in C^\infty(\mathbb R^2)$ be real-valued with $\rho(y)=0$ for $|y|\ge r$, where $r>0$. Then
--   $$w(x)=\int\rho(y)\,u(x-y)\,dy$$
--   is $C^2$ on $V_r=\{x:\overline B(x,r)\subseteq U\}$ and satisfies $\Delta w+k^2w=0$ classically there.
--
--   This generalises `helmholtz_mollify_classical` from normalised bumps to arbitrary smooth kernels. Radial kernels are needed for the mean-value argument, and Mathlib's `ContDiffBump` is not provably radial.
--
--   *Proof sketch.*
--   1. Near $x\in V_r$, $w=\tilde u\star\rho$ with $\tilde u=1_Ku$ for a compact $K\subseteq U$ that is slightly larger than $\overline B(x,r)$.
--   2. All derivatives fall on $\rho$, so $(\Delta+k^2)w(x)=\int u(t)\,(\Delta+k^2)[\rho(x-t)]\,dt$.
--   3. This vanishes by the weak equation with the test function $t\mapsto\rho(x-t)$.
-- source:
--   G. B. Folland, Introduction to Partial Differential Equations, 2nd ed., Section 0.C and proof of Thm. 6.33 (Weyl's lemma); L. Hormander, The Analysis of Linear Partial Differential Operators I, Thm. 4.1.1.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_mollify_classical_gen (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0)
    (ρ : R2 → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (r : ℝ) (hr0 : 0 < r)
    (hρr : ∀ y : R2, r ≤ ‖y‖ → ρ y = 0) :
    ContDiffOn ℝ 2 (fun x => ∫ y, (ρ y : ℂ) * u (x - y)) {x | Metric.closedBall x r ⊆ U} ∧
      IsHelmholtzOn {x | Metric.closedBall x r ⊆ U} k (fun x => ∫ y, (ρ y : ℂ) * u (x - y)) := by
  sorry

end RoughSurfaceScattering
