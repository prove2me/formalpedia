-- Prove2me | Theorems.hex_b9.hex_dc.Thm_FiniteEnergyPlane_graphDbarJet_eq_weightedJet
-- name    : FiniteEnergyPlane.graphDbarJet_eq_weightedJet
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:25:30.33718+00:00
-- url     : https://prove2.me/theorems/b9dc7045-c434-5063-8fc0-122e83addbfd
-- title:
--   The pointwise graph Cauchy--Riemann jet is the weighted 1-jet of the weighted fibre defect
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $w(z)=\prod_{\zeta\in\Gamma_0}|z-\zeta|$, $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and $\tilde J:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ arbitrary. Let $G=G_{\Phi,\tilde J}(z,b,P)$ be the fibre defect `graphDbarPoint` of the definition `FiniteEnergyPlane_GraphChart`, and $j(z,b,P,Q)$ the pointwise jet `graphDbarJet` of the same definition.
--
--   Let $v:\mathbb{C}\to\mathbb{C}$ be smooth and $z\in\mathbb{C}$ a point where $w$ is differentiable and $G$ is differentiable at $(z,v(z),Dv(z))$. Put $g(z')=w(z')\,G(z',v(z'),Dv(z'))$. Then
--   $$j\bigl(z,v(z),Dv(z),D^2v(z)\bigr)=\bigl(g(z),\;w(z)\,Dg(z)\bigr).$$
--
--   Role: identifies the graph Cauchy–Riemann map of `FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk` (Hofer–Wysocki–Zehnder (1999), Theorem 1.15) on the 2-jet of a smooth section with the weighted 1-jet of the weighted defect of its graph.
--
--   **Formalization Note** $Dv(z)$, $D^2v(z)$ and $Dg(z)$ are `iteratedFDeriv ℝ 1 v z`, `iteratedFDeriv ℝ 2 v z` and `iteratedFDeriv ℝ 1 g z`; $w$ is `cylWeight Γ₀`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (section $H(\tilde J,v)$ of the graph)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open scoped ContDiff

/-- **The pointwise graph Cauchy–Riemann jet is the weighted 1-jet of the weighted defect.** For a
smooth `v : ℂ → ℂ` and a point `z` where the weight `cylWeight Γ₀` is differentiable and the fibre
defect `graphDbarPoint Φ Jt` is differentiable at `(z, v z, Dv z)`, the jet
`graphDbarJet Φ Jt Γ₀ z (v z) (Dv z) (D²v z)` equals `(g z, cylWeight Γ₀ z • Dg z)` for
`g = cylWeight Γ₀ • graphDbarPoint Φ Jt (·, v ·, Dv ·)`. -/
theorem graphDbarJet_eq_weightedJet (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) := by
  sorry

end FiniteEnergyPlane
