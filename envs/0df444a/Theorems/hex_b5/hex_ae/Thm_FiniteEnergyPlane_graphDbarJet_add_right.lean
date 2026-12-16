-- Prove2me | Theorems.hex_b5.hex_ae.Thm_FiniteEnergyPlane_graphDbarJet_add_right
-- name    : FiniteEnergyPlane.graphDbarJet_add_right
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:22:31.1531+00:00
-- url     : https://prove2.me/theorems/b5aece9d-89a7-5b15-a507-d74bb776dd06
-- title:
--   The pointwise graph Cauchy--Riemann jet is affine in the second derivative
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and $\tilde J:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ arbitrary. We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`: for $z,b\in\mathbb{C}$, a real linear $P$ and a real bilinear $Q$, $j(z,b,P,Q)$ is the weighted 1-jet $\bigl(wG,\;w\,D(wG)\bigr)$ at $z$ of $w\,G_{\Phi,\tilde J}$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$, computed by the chain rule.
--
--   Then $Q\mapsto j(z,b,P,Q)$ is affine:
--   $$j(z,b,P,Q+Q')=j(z,b,P,Q)+j(z,b,P,Q')-j(z,b,P,0)\qquad\text{for all }Q,Q'.$$
--
--   Role: lets the graph Cauchy–Riemann map of `FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk` (Hofer–Wysocki–Zehnder (1999), Theorem 1.15) be treated as a superposition operator that is affine in the highest derivative.
--
--   **Formalization Note** $j$ is `graphDbarJet Φ Jt Γ₀ z b P Q` with `P : ℂ [×1]→L[ℝ] ℂ`, `Q Q' : ℂ [×2]→L[ℝ] ℂ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (section $H(\tilde J,v)$ of the graph)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- **The graph Cauchy–Riemann jet is affine in the second derivative.** For any chart `Φ`, any
field `Jt` and any point data `(z, b, P)`, the map `Q ↦ graphDbarJet Φ Jt Γ₀ z b P Q` is affine:
`jet (Q + Q') = jet Q + jet Q' - jet 0`. -/
theorem graphDbarJet_add_right (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q Q' : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b P (Q + Q') =
      graphDbarJet Φ Jt Γ₀ z b P Q + graphDbarJet Φ Jt Γ₀ z b P Q' -
        graphDbarJet Φ Jt Γ₀ z b P 0 := by
  sorry

end FiniteEnergyPlane
