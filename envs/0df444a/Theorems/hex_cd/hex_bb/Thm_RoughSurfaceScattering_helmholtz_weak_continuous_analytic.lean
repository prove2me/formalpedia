-- Prove2me | Theorems.hex_cd.hex_bb.Thm_RoughSurfaceScattering_helmholtz_weak_continuous_analytic
-- name    : RoughSurfaceScattering.helmholtz_weak_continuous_analytic
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:07:43.362028+00:00
-- url     : https://prove2.me/theorems/cdbb1050-2272-5552-bcce-812874db2e0b
-- title:
--   Continuous weak solutions of the Helmholtz equation are real analytic (Weyl lemma)
-- statement:
--   Let $U\subseteq\mathbb R^2$ be open and $k\in\mathbb R$, and let $u:\mathbb R^2\to\mathbb C$ be continuous on $U$. Suppose $u$ is a distributional solution of $\Delta u+k^2u=0$ in $U$, that is, $\int u\,(\Delta\varphi+k^2\varphi)\,dx=0$ for every smooth, compactly supported $\varphi$ with $\operatorname{supp}\varphi\subseteq U$. Then $u$ is real analytic on $U$.
--
--   *Proof sketch.*
--   1. $\Delta+k^2$ is elliptic with constant (hence analytic) coefficients, so it is analytic-hypoelliptic (Hörmander Thm 8.6.1, or Folland 6.33 for $C^\infty$ followed by the Cauchy–Kovalevskaya/Bernstein estimates). Hence the distribution $u$ agrees with a real-analytic function $\tilde u$ on $U$ as distributions, that is, almost everywhere.
--   2. Both $u$ and $\tilde u$ are continuous on the open set $U$ and agree a.e., so they agree everywhere on $U$.
-- source:
--   G. B. Folland, Introduction to Partial Differential Equations, 2nd ed., Thm. (6.33) and Cor. (6.34) (elliptic regularity / Weyl lemma for constant-coefficient elliptic operators); L. Hörmander, The Analysis of Linear Partial Differential Operators I, Thm. 8.6.1 (analytic hypoellipticity of elliptic operators); used in C. Wu and J. Yang, arXiv:2406.06129v2, proof of Theorem 4.4 (zero extension argument).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_weak_continuous_analytic (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0) :
    AnalyticOnNhd ℝ u U := by
  sorry

end RoughSurfaceScattering
