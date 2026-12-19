-- Prove2me | Theorems.hex_7a.hex_62.Thm_FiniteEnergyPlane_graphDbarJet_rescaled_bounds_near_puncture
-- name    : FiniteEnergyPlane.graphDbarJet_rescaled_bounds_near_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T11:00:07.243322+00:00
-- url     : https://prove2.me/theorems/7a62bf57-d18c-5625-9333-3d51faba2c4d
-- title:
--   Bounds for the weighted graph Cauchy--Riemann jet near a puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $\Lambda$ a real normed space and $(p,y)\mapsto J_p(y)\in\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ smooth on $\Lambda\times\mathbb{R}^4$ (no compatibility is assumed); $\tilde J_p$ is the symplectization structure built from $J_p$. Let $\Gamma_0$ be a finite subset of the open unit disk, $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, and let $\Phi$ be a graph chart of width $c$ around $(\Gamma_0,u_0)$ in the sense of the definition `FiniteEnergyPlane_GraphChart` (a tubular chart with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle in $e(B_\rho)$, and cylindrical asymptotics at the punctures). For $z\notin\Gamma_0$, $p\in\Lambda$, $a=(b,X)\in\mathbb{C}\times\mathcal L^1$ and $Y\in\mathcal L^2$ ($\mathcal L^k$ the real $k$-linear maps $\mathbb{C}^k\to\mathbb{C}$) let
--   $$\mathcal J_z(p,a,Y)=j_{\Phi,\tilde J_p}\bigl(z,\;b,\;w(z)^{-1}X,\;w(z)^{-2}Y\bigr),$$
--   where $j_{\Phi,\tilde J}(z,b,P,Q)$ is the pointwise weighted 1-jet of `graphDbarJet` (the weighted 1-jet of $w\,G_{\Phi,\tilde J}$ at $z$ along a section with value $b$, derivative $P$ and second derivative $Q$ at $z$).
--
--   Then for every $p_0\in\Lambda$ and every puncture $z_j\in\Gamma_0$ there are $\varepsilon>0$, $\delta>0$ and $M$ such that for all $z$ with $0<|z-z_j|<\varepsilon$, all $(p,a,Y)$ within distance $\delta$ of $(p_0,0,0)$ and all $m\le3$, the $m$-th derivative of $(p,a,Y)\mapsto\mathcal J_z(p,a,Y)$ at $(p,a,Y)$ has norm at most $M$.
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.graphDbarJet_rescaled_bounds_puncturedDisk` (uniform bounds for the weighted graph Cauchy–Riemann jet in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)).
--
--   **Formalization Note**: the graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`, the punctures satisfy `(Γ₀ : Set ℂ) ⊆ ball 0 1`, $\tilde J_p$ is `Jtilde H (J p)`, and $\mathcal J_z(p,a,Y)$ is `graphDbarJet Φ (Jtilde H (J p)) Γ₀ z a.1 ((cylWeight Γ₀ z)⁻¹ • a.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y)`. Derivatives are `iteratedFDeriv ℝ m` in the variable `(p, a, Y) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)`, at points of `ball (p₀, 0, 0) δ` (max norm on the product).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model near the punctures, cylindrical coordinates)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounds of the weighted graph Cauchy–Riemann
jet near a puncture. Let `Φ` be a graph chart of width `c` around `(Γ₀, u₀)` and `(p, y) ↦ J p y`
smooth. Write the pointwise jet in the weighted variables `(b, X, Y) = (v, w Dv, w² D²v)`,
`w = cylWeight Γ₀`. Then near each puncture `w₀ ∈ Γ₀` there are `ε, δ > 0` and `M` such that, for
`0 < |z - w₀| < ε`, the derivatives of order at most `3` of
`(p, a, Y) ↦ graphDbarJet Φ (Jtilde H (J p)) Γ₀ z a.1 (w(z)⁻¹ • a.2) (w(z)⁻² • Y)` are bounded by
`M` on the ball of radius `δ` around `(p₀, 0, 0)`. -/
theorem graphDbarJet_rescaled_bounds_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2)
            (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) x‖ ≤ M := by
  sorry

end FiniteEnergyPlane
