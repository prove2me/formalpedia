-- Prove2me | Theorems.hex_4a.hex_b4.Thm_FiniteEnergyPlane_graphDbarJet_zero_section_contDiffOn_puncturedDisk
-- name    : FiniteEnergyPlane.graphDbarJet_zero_section_contDiffOn_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:25:58.451773+00:00
-- url     : https://prove2.me/theorems/4ab4885d-0418-5c69-b29f-b69ffa7ce337
-- title:
--   The graph Cauchy--Riemann jet of the zero section over an embedded punctured disk is $L^4$ and $C^1$ in the parameter
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the weight $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$; the space $J^1_{\Gamma_0}$ of weighted $L^4$ 1-jets $(g,w\,Dg)$ and the space of weighted $L^4$ 2-jets $(v,w\,Dv,w^2D^2v)$, both for the measure $w^{-2}\,dA$ on the open unit disk; the space $W^{2,4}_{\Gamma_0}$ of the cylindrical metric on $\overline D\setminus\Gamma_0$ with real boundary values and the space $W^{1,4}_{\Gamma_0}\subseteq J^1_{\Gamma_0}$, both as closed spaces of weighted $L^4$ jets; and *graph charts* $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ of width $c>0$ around $(\Gamma_0,u_0)$, which are tubular charts with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle lying in $e(B_\rho)$, and cylindrical asymptotics at the punctures. The *graph Cauchy–Riemann map*
--   $$\mathcal G_\Phi:\Lambda\times W^{2,4}_{\Gamma_0}\to J^1_{\Gamma_0}$$
--   sends $(p,x)$ to the weighted 1-jet of $z\mapsto w(z)\,G_{\Phi,\tilde J_p}(z,v(z),Dv(z))$, computed pointwise from the jet $x$ of $v$ by the chain rule. Here $G_{\Phi,\tilde J_p}$ is the fibre defect of the graph of $v$, which vanishes exactly where the tangent planes of the graph are invariant under $\Phi^*\tilde J_p$. The graph Cauchy–Riemann operator $\mathcal F_\Phi$ of `graphDbarOp_contDiffOn_puncturedDisk` is $\mathcal G_\Phi$ wherever $\mathcal G_\Phi$ lies in $W^{1,4}_{\Gamma_0}$, and $0$ elsewhere. Let $\Phi$ be a graph chart of width $c>0$ around $(\Gamma_0,u_0)$.
--
--   Then there is $r>0$ such that:
--   - for every $p\in B(p_0,r)$ the pointwise weighted jet $z\mapsto j_{\Phi,\tilde J_p}(z,0,0,0)$ of the zero section (the integrand of $\mathcal G_\Phi(p,0)$) lies in $L^4(w^{-2}dA;\mathbb{C}\times\mathcal L^1)$;
--   - $p\mapsto\mathcal G_\Phi(p,0)\in J^1_{\Gamma_0}$ is $C^1$ on $B(p_0,r)$.
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.graphDbarMap_contDiffOn_puncturedDisk` (the graph Cauchy–Riemann map of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999) is $C^1$ near the base point).
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`. The graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`, the spaces are `cylW2p Γ₀`, `CylJet2 Γ₀`, `CylJet1 Γ₀` and `cylW1p Γ₀`, and the map is `fun q : Λ × cylW2p Γ₀ => graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀)`; the base point is `((p₀, 0) : Λ × cylW2p Γ₀)`. The jet of the zero section is `fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, membership is `MemLp … 4 (cylDiskMeasure Γ₀)`, and the map is `fun p => graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0`, with `ContDiffOn ℝ 1` on `ball p₀ r`.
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
`graphDbarOp_contDiffOn_puncturedDisk`, the pointwise graph Cauchy–Riemann jet of the zero section,
`z ↦ graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, lies in `L⁴(cylDiskMeasure Γ₀)` for every `p`
near `p₀`, and `p ↦ graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0 ∈ CylJet1 Γ₀` is `C¹` near `p₀`. -/
theorem graphDbarJet_zero_section_contDiffOn_puncturedDisk (H : V 1 → ℝ)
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
    ∃ r > 0, (∀ p ∈ ball p₀ r,
        MemLp (fun z => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀)) ∧
      ContDiffOn ℝ 1 (fun p => graphDbarMap Φ (Jtilde H (J p)) Γ₀ 0) (ball p₀ r) := by
  sorry

end FiniteEnergyPlane
