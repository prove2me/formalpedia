-- Prove2me | Theorems.hex_81.hex_ef.Thm_FiniteEnergyPlane_graphDbarPoint_jtilde_zero_eq_add
-- name    : FiniteEnergyPlane.graphDbarPoint_jtilde_zero_eq_add
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:39:26.608516+00:00
-- url     : https://prove2.me/theorems/81ef2996-32b6-5671-a24b-333405cc085f
-- title:
--   The graph fibre defect of a horizontal section: dependence on the complex structure
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`. For a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, the fibre defect $G_{\Phi,\tilde J}(z,b,P)\in\mathbb{C}$ (`graphDbarPoint`) of the graph with value $b$ and derivative $P$ at $z$ is $y_2-P(y_1)$, where $y=D\Phi(z,b)^{-1}\tilde J(\Phi(z,b))\,D\Phi(z,b)(1,P1)$. For $\Gamma=\emptyset$ (weight $1$) the jet is $j^\emptyset_{\Phi,\tilde J}(z,b,P,Q)=\bigl(G,\;DG\circ(1,P,Q)\bigr)$ with $G=G_{\Phi,\tilde J}(z,b,P)$ and $DG$ the derivative of $G_{\Phi,\tilde J}$ at $(z,b,P)$.
--
--   Let $H$ define a level $S=H^{-1}(1)$, let $J,J'$ be fields of endomorphisms of $\mathbb{R}^4$ with symplectization structures $\tilde J_J,\tilde J_{J'}$ (`Jtilde H J`), let $\Phi$ be a chart and $(q,b)\in\mathbb{C}^2$. Put $y=\Phi(q,b)$, $D=D\Phi(q,b)$, $x=\mathrm{proj}_H(y)$ and
--   $$\pi=\bigl(\tilde J_{\mathrm{id}}(y)-\tilde J_{0}(y)\bigr)\,D(1,0),$$
--   where $\mathrm{id}$ and $0$ denote the constant fields. Then
--   $$G_{\Phi,\tilde J_J}(q,b,0)=G_{\Phi,\tilde J_{J'}}(q,b,0)+\Bigl(D^{-1}\bigl((J(x)-J'(x))\,\pi\bigr)\Bigr)_2 .$$
--
--   Role: on a horizontal section the defect depends on the field only through the difference $J(x)-J'(x)$ applied to the vector $\pi$, which lies in the contact plane. Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $D^{-1}$ is `(fderiv ℝ Φ (q, b)).inverse` (`ContinuousLinearMap.inverse`, $0$ if $D$ is not invertible), $(\cdot)_2$ is `.2`, $\mathrm{proj}_H$ is `proj H`, and the constant fields are `fun _ => ContinuousLinearMap.id ℝ (V 1)` and `fun _ => 0`. No hypothesis on $H$, $J$, $J'$ or $\Phi$ is needed.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- Dependence of the graph fibre defect on the field, for a horizontal section. For fields
`J, J'`, a chart `Φ` and a point `(q, b)`, with `y = Φ (q, b)`, `D = DΦ(q, b)` and `x = proj H y`, the
defects of the horizontal graph through `(q, b)` for `J̃_J = Jtilde H J` and `J̃_{J'}` differ by the
second component of `D⁻¹ ((J x - J' x) (π))`, where `π = (J̃_{id} - J̃_0)(y) (D (1, 0))` (`id` and `0`
the constant fields; `D⁻¹` is `ContinuousLinearMap.inverse`, `0` if `D` is not invertible). -/
theorem graphDbarPoint_jtilde_zero_eq_add (H : V 1 → ℝ) (J J' : V 1 → V 1 →L[ℝ] V 1)
    (Φ : ℂ × ℂ → V 1) (q b : ℂ) :
    graphDbarPoint Φ (Jtilde H J) (q, b, 0) = graphDbarPoint Φ (Jtilde H J') (q, b, 0) +
      ((fderiv ℝ Φ (q, b)).inverse ((J (proj H (Φ (q, b))) - J' (proj H (Φ (q, b))))
        ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (q, b)) -
          Jtilde H (fun _ => 0) (Φ (q, b))) (fderiv ℝ Φ (q, b) (1, 0))))).2 := by
  sorry

end FiniteEnergyPlane
