-- Prove2me | Theorems.hex_67.hex_3a.Thm_JHolomorphic_exists_contDiffOn_eq_dbarJ_chart
-- name    : JHolomorphic.exists_contDiffOn_eq_dbarJ_chart
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:50:09.029487+00:00
-- url     : https://prove2.me/theorems/673a526a-7444-5920-822a-705c1493ebfa
-- title:
--   The Cauchy-Riemann operator of a section in a chart extends smoothly to the closed disk
-- statement:
--   Let $E$ be a real normed space, $O\subseteq E$ open, $J:E\to\operatorname{End}_{\mathbb{R}}(E)$ smooth on $O$, $r\in\mathbb{R}$, and $\Phi:\mathbb{C}\times E\to E$ smooth on $\bar D\times B_r(0)$, where $\bar D$ is the closed unit disk. Let $\xi:\mathbb{C}\to E$ be smooth on $\bar D$ with $\xi(z)\in B_r(0)$ and $\Phi(z,\xi(z))\in O$ for all $z\in\bar D$. Then there is $g$ smooth on $\bar D$ with
--   $$g(z)=\partial_su(z)+J(u(z))\,\partial_tu(z),\qquad u(w)=\Phi(w,\xi(w)),$$
--   for every $z$ in the open unit disk.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` (estimates for the Cauchy–Riemann operator of $\tilde J$ in a chart around an embedded holomorphic disk); it provides the smooth representatives of the residuals on the closed disk.
--
--   **Formalization Note**: smoothness on $\bar D$ is `ContDiffOn ℝ ∞ · (closedBall 0 1)` (for $\Phi$ on `closedBall 0 1 ×ˢ ball 0 r`, for $J$ on $O$), and $\partial_su+J(u)\partial_tu$ is `JHolomorphic.dbarJ J (fun w => Φ (w, ξ w)) z`.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Section 3.1 and Appendix B

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- `∂̄_J` of a section in a chart extends smoothly to the closed disk. Let `Φ : ℂ × E → E` be smooth on
`D̄ × B(0, r)`, let `J` be smooth on an open set `O ⊆ E`, and let `ξ` be smooth on `D̄` with
`ξ z ∈ B(0, r)` and `Φ (z, ξ z) ∈ O` for `z ∈ D̄`. Then there is a map `g` smooth on `D̄` that agrees on
the open disk with `∂̄_J (w ↦ Φ (w, ξ w))`. -/
theorem exists_contDiffOn_eq_dbarJ_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O) (r : ℝ)
    (Φ : ℂ × E → E) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξr : ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∈ ball (0 : E) r)
    (hξO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, ξ z) ∈ O) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = dbarJ J (fun w => Φ (w, ξ w)) z := by
  sorry

end JHolomorphic
