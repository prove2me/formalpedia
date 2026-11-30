-- Prove2me | Theorems.hex_68.hex_20.Thm_NullConeJT_jt_homogeneous_dilaton_eq28
-- name    : NullConeJT.jt_homogeneous_dilaton_eq28
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:05:57.53555+00:00
-- url     : https://prove2.me/theorems/6820c004-e170-5157-9feb-0e4f33ad02f9
-- title:
--   JT gravity §2.1 — The homogeneous dilaton equation for a common geometry and matter field
-- statement:
--   Let two solutions of the first-order JT bulk Euler equations be expressed in a common nondegenerate oriented coframe on an open chart. Give them the same matter scalar and AdS length $L$, and assume the multiplier fields are differentiable on the chart. Their torsion-free spin connections agree. If $\Delta\Phi=\Phi_2-\Phi_1$, then
--
--   $$\operatorname{tr}_g(\nabla^2\Delta\Phi)=\frac{2\Delta\Phi}{L^2},\qquad (\nabla^2\Delta\Phi)(v,w)=\frac{\Delta\Phi}{L^2}\,g(v,w)$$
--
--   for all tangent vectors $v,w$. Both derivatives use the common connection. The same first-order matter variation cancels between the two coframe equations.
-- source:
--   Venkatesa Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.8) from the JT action Eq. (2.2). https://arxiv.org/html/2611.34924v1#S2.E8

import Definitions.hex_c7.hex_7c.Def_NullConeJTDilatonHessian

open Set NullConeJT

theorem NullConeJT.jt_homogeneous_dilaton_eq28 (D : Set Point) (L : ℝ) (e0 e1 ω₁ ω₂ : OneForm) (φ : Point → ℝ)
    (m₁ m₂ : Fin 3 → Point → ℝ) (openD : IsOpen D)
    (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (regular₁ : ∀ i p, p ∈ D → DifferentiableAt ℝ (m₁ i) p)
    (regular₂ : ∀ i p, p ∈ D → DifferentiableAt ℝ (m₂ i) p)
    (first : jtBulkStationaryOn L D ⟨e0, e1, ω₁, m₁, φ⟩)
    (second : jtBulkStationaryOn L D ⟨e0, e1, ω₂, m₂, φ⟩) :
    EqOn ω₂ ω₁ D ∧ ∀ p ∈ D,
      let ΔΦ := m₂ 2 - m₁ 2
      let H := jtCovariantHessian e0 e1 ω₁ ΔΦ p
      jtCoframeTrace (e0 p) (e1 p) H = 2 * (ΔΦ p / L ^ 2) ∧
        ∀ v w, H v w = (ΔΦ p / L ^ 2) * metric e0 e1 p v w := by sorry
