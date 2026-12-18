-- Prove2me | Theorems.hex_c4.hex_55.Thm_FiniteEnergyPlane_graphDbarJet_weight_rescale
-- name    : FiniteEnergyPlane.graphDbarJet_weight_rescale
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:37:19.172953+00:00
-- url     : https://prove2.me/theorems/c455749e-93a8-577c-8cb2-542d53b3a5af
-- title:
--   Rescaling identity for the weighted graph Cauchy--Riemann jet
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`: for a chart $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$, a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, a finite set $\Gamma\subset\mathbb{C}$ with weight $w_\Gamma(z)=\prod_{z_j\in\Gamma}|z-z_j|$, a point $z$, a value $b\in\mathbb{C}$, a real linear $P$ and a real bilinear $Q$, $j^\Gamma_{\Phi,\tilde J}(z,b,P,Q)=\bigl(w_\Gamma G,\;w_\Gamma\,(Dw_\Gamma\otimes G+w_\Gamma\,DG\circ(1,P,Q))\bigr)$, where $G=G_{\Phi,\tilde J}(z,b,P)$ is the fibre defect `graphDbarPoint` of the graph with value $b$ and derivative $P$ at $z$ and $DG$ its derivative (the weighted 1-jet of $w_\Gamma G$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$). For $\Gamma=\emptyset$ the weight is $1$.
--
--   Let $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ be any map, $\tilde J$ a field with $\tilde J(c\,y)=\tilde J(y)$ for all $y$, where $c\neq0$ is a real number, $\Gamma_0\subset\mathbb{C}$ finite, $z\notin\Gamma_0$ and $w=w_{\Gamma_0}(z)>0$. Define the rescaled chart
--   $$\hat\Phi(q_1,q_2)=c\,\Phi(z+w\,q_1,\;q_2).$$
--   Then for all $b$, $X$ and $Y$, writing $\hat j=j^{\emptyset}_{\hat\Phi,\tilde J}(0,b,X,Y)=(\hat j_1,\hat j_2)$,
--   $$j^{\Gamma_0}_{\Phi,\tilde J}\bigl(z,\;b,\;w^{-1}X,\;w^{-2}Y\bigr)=\bigl(\hat j_1,\;\hat j_2+Dw_{\Gamma_0}(z)\otimes\hat j_1\bigr).$$
--
--   Role: expresses the weighted jet in the weighted variables $(v,w\,Dv,w^2D^2v)$ through the unweighted jet of a chart rescaled by the weight; used for estimates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $j^{\Gamma}_{\Phi,\tilde J}(z,b,P,Q)$ is `graphDbarJet Φ Jt Γ z b P Q`, $w$ is `cylWeight Γ₀ z`, $\hat\Phi$ is `fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)`, $w^{-2}Y$ is `((cylWeight Γ₀ z)⁻¹) ^ 2 • Y`, and $Dw\otimes\hat j_1$ is `(continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm ((fderiv ℝ (cylWeight Γ₀) z).smulRight ĵ₁)`. No regularity of $\Phi$ or $\tilde J$ is assumed.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the weighted graph Cauchy–Riemann jet
in the weighted variables `(b, X, Y) = (v, w Dv, w² D²v)`, `w = cylWeight Γ₀`, equals the
unweighted jet (`Γ₀ = ∅`) at `0` of the chart rescaled by the weight in the base and by a constant
`c` in the target, `q ↦ c • Φ (z + w(z) q.1, q.2)`, up to the term `Dw(z) ⊗ G` of the weight
derivative. Here `J̃` is invariant under `y ↦ c • y`. -/
theorem graphDbarJet_weight_rescale (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (Γ₀ : Finset ℂ) (z : ℂ)
    (hz : z ∉ (Γ₀ : Set ℂ)) (b : ℂ) (X : ℂ [×1]→L[ℝ] ℂ) (Y : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b ((cylWeight Γ₀ z)⁻¹ • X) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y) =
      ((graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).1,
        (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).2 +
          (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm ((fderiv ℝ (cylWeight Γ₀) z).smulRight
            (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
              b X Y).1)) := by
  sorry

end FiniteEnergyPlane
