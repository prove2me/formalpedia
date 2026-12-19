-- Prove2me | Theorems.hex_66.hex_f7.Thm_FiniteEnergyPlane_graphDbarJet_rescaled_bounds_puncturedDisk
-- name    : FiniteEnergyPlane.graphDbarJet_rescaled_bounds_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:24:55.049778+00:00
-- url     : https://prove2.me/theorems/66f7ffbf-7839-525a-af93-6271c460ae74
-- title:
--   Uniform bounds for the weighted graph Cauchy--Riemann jet over an embedded punctured disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the weight $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$; the space $J^1_{\Gamma_0}$ of weighted $L^4$ 1-jets $(g,w\,Dg)$ and the space of weighted $L^4$ 2-jets $(v,w\,Dv,w^2D^2v)$, both for the measure $w^{-2}\,dA$ on the open unit disk; the space $W^{2,4}_{\Gamma_0}$ of the cylindrical metric on $\overline D\setminus\Gamma_0$ with real boundary values and the space $W^{1,4}_{\Gamma_0}\subseteq J^1_{\Gamma_0}$, both as closed spaces of weighted $L^4$ jets; and *graph charts* $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ of width $c>0$ around $(\Gamma_0,u_0)$, which are tubular charts with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle lying in $e(B_\rho)$, and cylindrical asymptotics at the punctures. The *graph Cauchy–Riemann map*
--   $$\mathcal G_\Phi:\Lambda\times W^{2,4}_{\Gamma_0}\to J^1_{\Gamma_0}$$
--   sends $(p,x)$ to the weighted 1-jet of $z\mapsto w(z)\,G_{\Phi,\tilde J_p}(z,v(z),Dv(z))$, computed pointwise from the jet $x$ of $v$ by the chain rule. Here $G_{\Phi,\tilde J_p}$ is the fibre defect of the graph of $v$, which vanishes exactly where the tangent planes of the graph are invariant under $\Phi^*\tilde J_p$. The graph Cauchy–Riemann operator $\mathcal F_\Phi$ of `graphDbarOp_contDiffOn_puncturedDisk` is $\mathcal G_\Phi$ wherever $\mathcal G_\Phi$ lies in $W^{1,4}_{\Gamma_0}$, and $0$ elsewhere. Let $\Phi$ be a graph chart of width $c>0$ around $(\Gamma_0,u_0)$.
--
--   For $z\in D^*=\{|z|<1\}\setminus\Gamma_0$, $p\in\Lambda$, $a=(b,X)\in\mathbb{C}\times\mathcal L^1$ and $Y\in\mathcal L^2$ (where $\mathcal L^k$ is the space of real $k$-linear maps $\mathbb{C}^k\to\mathbb{C}$) let
--   $$\mathcal J_p(z,a,Y)=j_{\Phi,\tilde J_p}\bigl(z,\;b,\;w(z)^{-1}X,\;w(z)^{-2}Y\bigr)\in\mathbb{C}\times\mathcal L^1,$$
--   where $j_{\Phi,\tilde J}(z,b,P,Q)$ is the pointwise weighted 1-jet $\bigl(wG,\;w\,D(wG)\bigr)$ of $w\,G_{\Phi,\tilde J}$ at $z$ for a section with value $b$, derivative $P$ and second derivative $Q$ at $z$ (the integrand of $\mathcal G_\Phi$); thus $\mathcal J_p$ is that jet written in the weighted variables $(v,w\,Dv,w^2D^2v)$.
--
--   Then there are $r,c_1>0$ and $K$ such that, with $B=B(0,c_1)\subset\mathbb{C}\times\mathcal L^1$:
--   - for every $p\in B(p_0,r)$, $(z,a,Y)\mapsto\mathcal J_p(z,a,Y)$ is continuous on $D^*\times B\times\mathcal L^2$;
--   - for every $z\in D^*$, $(p,a,Y)\mapsto\mathcal J_p(z,a,Y)$ is $C^3$ on $B(p_0,r)\times B\times\mathcal L^2$;
--   - for $k\le3$, $z\in D^*$, $p\in B(p_0,r)$, $a\in B$ and $Y\in\mathcal L^2$, the $k$-th derivative of $(p,a,Y)\mapsto\mathcal J_p(z,a,Y)$ has norm at most $K(1+|Y|)$.
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.graphDbarMap_contDiffOn_puncturedDisk` (the graph Cauchy–Riemann map of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999) is $C^1$ near the base point).
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`. The graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`, the spaces are `cylW2p Γ₀`, `CylJet2 Γ₀`, `CylJet1 Γ₀` and `cylW1p Γ₀`, and the map is `fun q : Λ × cylW2p Γ₀ => graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀)`; the base point is `((p₀, 0) : Λ × cylW2p Γ₀)`. Here $\mathcal J_p(z,a,Y)$ is `graphDbarJet Φ (Jtilde H (J p)) Γ₀ z a.1 ((cylWeight Γ₀ z)⁻¹ • a.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y)` with `a : ℂ × (ℂ [×1]→L[ℝ] ℂ)`, `Y : ℂ [×2]→L[ℝ] ℂ`; $D^*$ is `ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)`; derivatives are `iteratedFDeriv ℝ k` in the variable `(p, a, Y) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: chart $\Phi:\dot D\times B\to\mathbb{R}\times M$, graphs $v$, section $H(\tilde J,v)$, equations (86)-(91))

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: in the setting of
`graphDbarOp_contDiffOn_puncturedDisk`, write the pointwise graph Cauchy–Riemann jet in the weighted
variables `(b, X, Y) = (v, w Dv, w² D²v)`, `w = cylWeight Γ₀`. On the punctured open unit disk, for
`p` near `p₀` and `(b, X)` near `0`, it is continuous, `C³` in `(p, b, X, Y)`, and its derivatives of
order at most `3` are bounded by `K (1 + ‖Y‖)`, uniformly in `z`. -/
theorem graphDbarJet_rescaled_bounds_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∃ K : ℝ,
      (∀ p ∈ ball p₀ r, ContinuousOn (fun w : ℂ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J p)) Γ₀ w.1 w.2.1.1 ((cylWeight Γ₀ w.1)⁻¹ • w.2.1.2) (((cylWeight Γ₀ w.1)⁻¹) ^ 2 • w.2.2))
        ((ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      (∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ContDiffOn ℝ 3 (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2))
        (ball p₀ r ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      ∀ k ≤ 3, ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁, ∀ Q : (ℂ [×2]→L[ℝ] ℂ),
        ‖iteratedFDeriv ℝ k (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) (p, a, Q)‖ ≤ K * (1 + ‖Q‖) := by
  sorry

end FiniteEnergyPlane
