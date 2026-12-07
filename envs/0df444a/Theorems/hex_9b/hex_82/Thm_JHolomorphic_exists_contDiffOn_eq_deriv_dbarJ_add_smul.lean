-- Prove2me | Theorems.hex_9b.hex_82.Thm_JHolomorphic_exists_contDiffOn_eq_deriv_dbarJ_add_smul
-- name    : JHolomorphic.exists_contDiffOn_eq_deriv_dbarJ_add_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T18:04:33.635775+00:00
-- url     : https://prove2.me/theorems/9b8279c5-60b7-533d-818d-a6aa24705c76
-- title:
--   The linearized Cauchy–Riemann operator preserves smoothness up to the boundary of the disk
-- statement:
--   Let $E$ be a real normed space, $O\subseteq E$ open and $J:E\to\mathrm{L}(E,E)$ smooth on $O$. Let $u,\eta:\mathbb{C}\to E$ be smooth on the closed unit disk $\bar D$, with $u(\bar D)\subseteq O$, and write $\bar\partial_J w=\partial_s w+J(w)\,\partial_t w$ for maps $w:\mathbb{C}\to E$, $z=s+it$.
--
--   Then there is a map $g:\mathbb{C}\to E$, smooth on $\bar D$, with
--   $$g(z)=\frac{d}{d\tau}\Big|_{\tau=0}\bar\partial_J(u+\tau\eta)(z)\qquad\text{for all } z \text{ in the open unit disk } D.$$
--
--   Role: the linearized Cauchy–Riemann operator at a map smooth up to the boundary sends fields smooth up to the boundary to maps smooth up to the boundary, as required by the compactness and regularity statements for the linearization (e.g. `FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel`).
--
--   **Formalization Note** $\bar\partial_J$ is `JHolomorphic.dbarJ J`, smoothness on $\bar D$ is `ContDiffOn ℝ ∞ · (closedBall 0 1)`, and the derivative in $\tau$ is `deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0`.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, § 3.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- The linearized operator `η ↦ d/dτ|₀ ∂̄_J (u + τ η)` of a map smooth on the closed unit disk extends
smoothly to the closed disk. Let `J` be smooth on an open set `O ⊆ E` and let `u`, `η` be smooth on
`D̄` with `u z ∈ O` for `z ∈ D̄`. Then there is a map `g` smooth on `D̄` that agrees on the open disk
with `z ↦ d/dτ|₀ ∂̄_J (u + τ η) z`. -/
theorem exists_contDiffOn_eq_deriv_dbarJ_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (u η : ℂ → E) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (huO : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ O) (hη : ContDiffOn ℝ ∞ η (closedBall 0 1)) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  sorry

end JHolomorphic
