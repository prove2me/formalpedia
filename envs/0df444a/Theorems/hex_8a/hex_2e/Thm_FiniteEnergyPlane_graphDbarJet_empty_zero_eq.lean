-- Prove2me | Theorems.hex_8a.hex_2e.Thm_FiniteEnergyPlane_graphDbarJet_empty_zero_eq
-- name    : FiniteEnergyPlane.graphDbarJet_empty_zero_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:39:27.180563+00:00
-- url     : https://prove2.me/theorems/8a2ef126-3449-5f35-9c72-ea1a51f11a25
-- title:
--   The unweighted graph Cauchy--Riemann jet along a section with vanishing derivatives
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`. For a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, the fibre defect $G_{\Phi,\tilde J}(z,b,P)\in\mathbb{C}$ (`graphDbarPoint`) of the graph with value $b$ and derivative $P$ at $z$ is $y_2-P(y_1)$, where $y=D\Phi(z,b)^{-1}\tilde J(\Phi(z,b))\,D\Phi(z,b)(1,P1)$. For $\Gamma=\emptyset$ (weight $1$) the jet is $j^\emptyset_{\Phi,\tilde J}(z,b,P,Q)=\bigl(G,\;DG\circ(1,P,Q)\bigr)$ with $G=G_{\Phi,\tilde J}(z,b,P)$ and $DG$ the derivative of $G_{\Phi,\tilde J}$ at $(z,b,P)$.
--
--   Let $z,b\in\mathbb{C}$ and suppose $G_{\Phi,\tilde J}$ is differentiable at $(z,b,0)$. Put $g(q)=G_{\Phi,\tilde J}(q,b,0)$. Then
--   $$j^\emptyset_{\Phi,\tilde J}(z,b,0,0)=\bigl(g(z),\;Dg(z)\bigr).$$
--
--   Role: identifies the unweighted jet of the horizontal section with value $b$ through $z$ with the 1-jet of the defect along the horizontal line. Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the jet is `graphDbarJet Φ Jt ∅ z b 0 0`; $Dg(z)$ appears as the $1$-multilinear map `(continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)`; the hypothesis is `DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, 0)`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- The unweighted graph Cauchy–Riemann jet along a section with vanishing first and second
derivative at `z`. If the fibre defect `graphDbarPoint Φ Jt` is differentiable at `(z, b, 0)`, then
`graphDbarJet Φ Jt ∅ z b 0 0` is the pair consisting of the value at `z` of `g q = graphDbarPoint Φ Jt
(q, b, 0)` and of the derivative of `g` at `z` (as a `1`-multilinear map). -/
theorem graphDbarJet_empty_zero_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) := by
  sorry

end FiniteEnergyPlane
