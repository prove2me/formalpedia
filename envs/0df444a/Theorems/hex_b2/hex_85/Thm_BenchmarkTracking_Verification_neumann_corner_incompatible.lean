-- Prove2me | Theorems.hex_b2.hex_85.Thm_BenchmarkTracking_Verification_neumann_corner_incompatible
-- name    : BenchmarkTracking.Verification.neumann_corner_incompatible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:55:54.285212+00:00
-- url     : https://prove2.me/theorems/b2855c88-b377-538e-a7cd-8e0024dea3da
-- title:
--   No $C^2$ solution with $f_r(0,h)=0$, $f_h(r,0)=\beta e^{-r}$ unless $\beta=0$
-- statement:
--   **Corner compatibility for the Neumann problems (3.15) and (3.38)**: on the closed quadrant, the two Neumann conditions of (3.15) admit no $C^2$ solution unless $\beta=0$.
--
--   Let $f:\mathbb R^2\to\mathbb R$ and $\beta\in\mathbb R$. Suppose $f$ is of class $C^2$ on the closed quadrant $\mathbb R_+^2=[0,\infty)^2$, and that it satisfies the Neumann conditions
--
--   $$
--   f_r(0,h)=0\quad(h\ge0),\qquad f_h(r,0)=\beta e^{-r}\quad(r\ge0),
--   $$
--
--   where the partial derivatives are taken within $[0,\infty)$, so one-sided on the boundary. Then
--
--   $$
--   \beta=0 .
--   $$
--
--   The reason is that for a $C^2$ function the mixed second derivative at the corner $(0,0)$ is symmetric. Differentiating the first condition along the edge $r=0$ gives $f_{rh}(0,0)=0$, while differentiating the second along the edge $h=0$ gives $f_{hr}(0,0)=-\beta$.
--
--   This bears on the Neumann problems (3.15) and (3.38) of the source (p. 10 and p. 16). These carry exactly these boundary conditions with $\beta>0$, so they have no classical solution that is $C^2$ up to the corner. In particular the function $\varphi$ of (3.13) cannot be $C^2$ on the closed quadrant, because it satisfies both Neumann conditions (Lemma 3.3). Its mixed derivative (3.18) is discontinuous at $(0,0)$: it tends to $-\beta$ along $h\downarrow0$ and to $0$ along $r\downarrow0$. The regularity class $C^{2,2}(\mathbb R^2_+)$ in Lemma 3.4 has to be read as excluding the corner.
--
--   **Formalization Note** $C^2$ on the quadrant is `ContDiffOn ℝ 2` on `Ici 0 ×ˢ Ici 0`, and the partial derivatives `pd2₁`, `pd2₂` are the derivatives of the coordinate sections within `Ici 0`, as in the predicates `IsClassicalSol315` and `IsClassicalSol338`.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4: boundary conditions of the Neumann problem (3.15), p. 10 (and (3.38), p. 16), against the regularity claim phi in C^{2,2}(R^2_+) of Lemma 3.4, p. 10; corner compatibility via symmetry of second derivatives

import Mathlib
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis

open Set

namespace BenchmarkTracking.Verification

theorem neumann_corner_incompatible {f : ℝ → ℝ → ℝ} {β : ℝ}
    (hf : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ h : ℝ, 0 ≤ h → pd2₁ f (Ici 0) 0 h = 0)
    (h2 : ∀ r : ℝ, 0 ≤ r → pd2₂ f (Ici 0) r 0 = β * Real.exp (-r)) : β = 0 := by sorry

end BenchmarkTracking.Verification
