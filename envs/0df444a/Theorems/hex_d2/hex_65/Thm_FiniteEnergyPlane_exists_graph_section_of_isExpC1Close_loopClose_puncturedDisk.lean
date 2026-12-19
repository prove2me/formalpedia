-- Prove2me | Theorems.hex_d2.hex_65.Thm_FiniteEnergyPlane_exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk
-- name    : FiniteEnergyPlane.exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:16:44.944247+00:00
-- url     : https://prove2.me/theorems/d265e963-59cb-5add-8511-1d466601ff07
-- title:
--   Punctured disks close to an embedded punctured disk, with exponential control on the ends and close boundary loops, give small sections with zero fibre defect in a graph chart
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   For $r,\alpha,\eta$ we use the closeness `FiniteEnergyPlane.IsExpC1Close` (definition `FiniteEnergyPlane_ExpC1Close`): $(\Gamma,u)$ is $\eta$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ if a bijection $\sigma:\Gamma\to\Gamma_0$ moves each puncture by less than $\eta$, the symplectization coordinates $\varphi=(a,\pi)$ of $u$ and $u_0$ and their first derivatives differ by less than $\eta$ at every point of the closed unit disk at distance at least $r$ from $\Gamma\cup\Gamma_0$, and on each end, in cylindrical coordinates $(s,t)$ with $e^{-2\pi s}<2r$ and after a shift of these coordinates, the end of $u$ at $z$ and that of $u_0$ at $\sigma(z)$ and their first derivatives differ by at most $\eta e^{-\alpha s}$.
--
--   We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the weight $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$; *graph charts* $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ of width $c>0$ around $(\Gamma_0,u_0)$, which are tubular charts with $\Phi(z,0)=u_0(z)$, fibres over real $b$ on the unit circle lying in $e(B_\rho)$, and cylindrical asymptotics at the punctures; and the *fibre defect* $G_{\Phi,\tilde J_p}(z,b,P)$ of a section with value $b$ and derivative $P$ at $z$, which vanishes exactly where the tangent plane of its graph is invariant under $\Phi^*\tilde J_p$. Let $\Phi$ be a graph chart of width $c>0$ around $(\Gamma_0,u_0)$. Assume that the fibres over the boundary circle lift continuously to the parameter disk: there is a continuous $g:\mathbb R\times\mathbb R\to\mathbb C$ with $g(t,b)\in B_\rho$ and $\Phi(e^{2\pi it},b)=e(g(t,b))$ for all $t$ and all real $b$ with $|b|<c$.
--
--   Then for every $\alpha>0$ there are $r_0>0$ and $\beta>0$, for every $0<r\le r_0$ a constant $K$, and for every $\kappa>0$ an $\varepsilon>0$ with the following property. Every bad disk $(p,\Gamma,u)$ with $\|p-p_0\|<\varepsilon$ that is $\varepsilon$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ and whose boundary loop is uniformly $\varepsilon$-close to that of $u_0$ in the parameter disk yields a map $v:\mathbb C\to\mathbb C$, smooth on $\mathbb C\setminus\Gamma_0$ and real on the unit circle, such that for all $z$ in the open unit disk minus $\Gamma_0$
--   $$|v(z)|<c,\qquad |v|\le\kappa w^{\beta},\qquad w\,\|Dv\|\le\kappa w^{\beta},\qquad w^3\|D^3v\|\le K,\qquad G_{\Phi,\tilde J_p}(z,v(z),Dv(z))=0 .$$
--
--   Role: punctured disks near a given one give small sections satisfying the graph equation in a graph chart, with estimates in the cylindrical metric that are uniform up to the punctures and the boundary; part of the local description of the punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999). Used for `FiniteEnergyPlane.graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk`. The map $v$ is not asserted to parametrize $u$: only its graph equation and its estimates are recorded.
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`. The graph chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`, the weight is `cylWeight Γ₀`, $D^kv$ is `iteratedFDeriv ℝ k v`, $w^\beta$ is a real power, and the fibre defect is `graphDbarPoint Φ (Jtilde H (J p)) (z, v z, iteratedFDeriv ℝ 1 v z)`. The closeness is `IsExpC1Close H r α ε Γ u Γ₀ u₀`. Closeness of the boundary loops is `∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧ HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε`, that is $|c(t)-c_0(t)|<\varepsilon$ for all $t$, where $u(e^{2\pi it})=e(c(t))$ and $u_0(e^{2\pi it})=e(c_0(t))$ (such loops are unique, because `e` is injective on `ball 0 ρ`). The lift is `∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball 0 ρ ∧ Φ (ccwLoop 1 t, b) = e (g (t, b))`. It does not follow from `IsGraphChart`, because `e` is assumed injective only on the open disk `ball 0 ρ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: chart $\Phi:\dot D\times B\to\mathbb{R}\times M$, graphs $v$ with $v(\partial D)\subset\mathbb{R}\times\{0\}$, section $H(\tilde J,v)$, equations (86)-(91), Lemma 11.1)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: punctured disks close to an embedded punctured
disk give small sections with zero fibre defect in a graph chart. Setting, family `p ↦ J p`, base disk `(p₀, Γ₀, u₀)` and chart
`Φ` of width `c` as in `graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk`; `w = cylWeight Γ₀`.
For every `α > 0` there are `r₀ > 0` and `β > 0`, for every `0 < r ≤ r₀` a constant `K`, and for every
`κ > 0` an `ε > 0` such that every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`, `‖p - p₀‖ < ε`,
`IsExpC1Close H r α ε Γ u Γ₀ u₀` and boundary loop uniformly `ε`-close to that of `u₀` in the parameter
disk, yields a section `v : ℂ → ℂ`, smooth off `Γ₀` and real on the unit circle, such that on the open unit
disk minus `Γ₀`: `‖v‖ < c`, `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β`, `w ^ 3 ‖D³v‖ ≤ K`, and the fibre defect
`graphDbarPoint Φ (Jtilde H (J p)) (z, v z, Dv z)` vanishes. -/
theorem exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ K : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
            ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K ∧
            graphDbarPoint Φ (Jtilde H (J p)) (z, v z, iteratedFDeriv ℝ 1 v z) = 0 := by
  sorry

end FiniteEnergyPlane
