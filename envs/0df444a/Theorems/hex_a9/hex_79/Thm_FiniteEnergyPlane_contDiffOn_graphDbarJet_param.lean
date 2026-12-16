-- Prove2me | Theorems.hex_a9.hex_79.Thm_FiniteEnergyPlane_contDiffOn_graphDbarJet_param
-- name    : FiniteEnergyPlane.contDiffOn_graphDbarJet_param
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:50:13.628684+00:00
-- url     : https://prove2.me/theorems/a979a6ab-b0bd-5400-9873-3daff4379f85
-- title:
--   Joint smoothness of the pointwise graph Cauchy--Riemann jet
-- statement:
--   Let $\Lambda$ be a real normed space, $W\subseteq\mathbb{C}\times\mathbb{C}$ open and $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ smooth on $W$ with bijective derivative at every point of $W$. Let $O\subseteq\mathbb{R}^4$ be open with $\Phi(W)\subseteq O$ and let $(p,y)\mapsto\tilde J_p(y)\in\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ be smooth on $\Lambda\times O$. Let $\Gamma_0\subset\mathbb{C}$ be finite. We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart`: for $z,b\in\mathbb{C}$, a real linear $P$ and a real bilinear $Q$, $j_{\Phi,\tilde J}(z,b,P,Q)$ is the weighted 1-jet $\bigl(wG,\;w\,D(wG)\bigr)$ at $z$, $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, of $w\,G_{\Phi,\tilde J}$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$, computed by the chain rule. Then
--   $$(p,z,b,P,Q)\mapsto j_{\Phi,\tilde J_p}(z,b,P,Q)$$
--   is smooth on the set of $(p,z,b,P,Q)$ with $(z,b)\in W$ and $z\notin\Gamma_0$.
--
--   Role: regularity of the pointwise nonlinearity of graph Cauchy–Riemann operators in tubular charts, jointly in the parameter; used in the Fredholm theory of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the map is `fun x : Λ × ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) => graphDbarJet Φ (Jt x.1) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2`, smooth is `ContDiffOn ℝ ∞`, and the set is `{x | (x.2.1, x.2.2.1) ∈ W ∧ x.2.1 ∉ (Γ₀ : Set ℂ)}`; bijectivity is `Function.Bijective (fderiv ℝ Φ q)`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: section $H(\tilde J,v)$ of the graph)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- Joint smoothness of the pointwise graph Cauchy–Riemann jet. Let `Φ : ℂ × ℂ → V 1` be smooth with
bijective derivative on an open set `W`, and let `(p, y) ↦ Jt p y` be smooth on `Λ × O` for an open
`O ⊆ V 1` containing `Φ(W)`. Then `(p, z, b, P, Q) ↦ graphDbarJet Φ (Jt p) Γ₀ z b P Q` is smooth on
the set where `(z, b) ∈ W` and `z ∉ Γ₀`. -/
theorem contDiffOn_graphDbarJet_param {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Φ : ℂ × ℂ → V 1) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hbij : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ q))
    (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ O))
    (hΦO : ∀ q ∈ W, Φ q ∈ O) (Γ₀ : Finset ℂ) :
    ContDiffOn ℝ ∞ (fun x : Λ × ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jt x.1) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | (x.2.1, x.2.2.1) ∈ W ∧ x.2.1 ∉ (Γ₀ : Set ℂ)} := by
  sorry

end FiniteEnergyPlane
