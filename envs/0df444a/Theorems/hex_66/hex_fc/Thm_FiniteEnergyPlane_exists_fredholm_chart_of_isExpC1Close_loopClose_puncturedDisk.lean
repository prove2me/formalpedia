-- Prove2me | Theorems.hex_66.hex_fc.Thm_FiniteEnergyPlane_exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk
-- name    : FiniteEnergyPlane.exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-19T08:01:08.411375+00:00
-- url     : https://prove2.me/theorems/66fcf957-744d-5ba8-addd-ebea14f515d6
-- title:
--   A local Fredholm chart of negative index at an embedded punctured disk, capturing the $C^1$-close punctured disks with exponential control on the ends and close boundary loops
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$. In addition, at every $\|p\|<\delta$ the parameter derivatives $\partial_qJ_p$ approximate, uniformly on $S$ and on $\xi$, every smooth field tangent to the compatible structures at $J_p$.
--
--   For $r,\alpha,\eta$ we use the closeness `FiniteEnergyPlane.IsExpC1Close` (definition `FiniteEnergyPlane_ExpC1Close`): $(\Gamma,u)$ is $\eta$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ if a bijection $\sigma:\Gamma\to\Gamma_0$ moves each puncture by less than $\eta$, the symplectization coordinates $\varphi=(a,\pi)$ of $u$ and $u_0$ and their first derivatives differ by less than $\eta$ at every point of the closed unit disk at distance at least $r$ from $\Gamma\cup\Gamma_0$, and on each end, in cylindrical coordinates $(s,t)$ with $e^{-2\pi s}<2r$ and after a shift of these coordinates, the end of $u$ at $z$ and that of $u_0$ at $\sigma(z)$ and their first derivatives differ by at most $\eta e^{-\alpha s}$.
--
--   Then there are a separable real Banach space $E$, a real Banach space $Z$, an open set $U\subseteq\Lambda\times E$, a map $F:\Lambda\times E\to Z$ of class $C^1$ on $U$ and a point $x_0\in E$ with $(p_0,x_0)\in U$ and $F(p_0,x_0)=0$ such that:
--
--   - the derivative $DF(p_0,x_0)$ is onto, and the partial derivative $D_xF(p_0,x_0)$ is Fredholm of negative index;
--   - for every $\alpha>0$ there is $r_0>0$ such that for every $0<r\le r_0$ and every neighbourhood $W$ of $(p_0,x_0)$ there is $\varepsilon>0$ such that every bad disk $(p,\Gamma,u)$ with $\|p-p_0\|<\varepsilon$ that is $\varepsilon$-close to $(\Gamma_0,u_0)$ in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$ and whose boundary loop is uniformly $\varepsilon$-close to that of $u_0$ in the parameter disk yields some $x\in E$ with $(p,x)\in W$ and $F(p,x)=0$.
--
--   Role: the Banach-space part of the local Fredholm description, with negative index, of the punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999), over a Banach family of compatible structures; used for `FiniteEnergyPlane.exists_fredholm_chart_loopClose_puncturedDisk`.
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_loopClose_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`, and the density hypothesis with `fderiv ℝ (fun p' => J p' x) p q`. The Banach spaces are types in `Type`; Fredholm is `ContinuousLinearMap.IsFredholm`, the index is `FredholmBanach.index`, $D_xF$ is `(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)` and "onto" is `(fderiv ℝ F q).range = ⊤`. The closeness is `IsExpC1Close H r α ε Γ u Γ₀ u₀` and neighbourhoods are `W ∈ 𝓝 (p₀, x₀)`. Closeness of the boundary loops is `∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧ HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε`, that is $|c(t)-c_0(t)|<\varepsilon$ for all $t$, where $u(e^{2\pi it})=e(c(t))$ and $u_0(e^{2\pi it})=e(c_0(t))$ (such loops are unique, because `e` is injective on `ball 0 ρ`).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 5 (Fredholm theory) and Lemma 11.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a local Fredholm chart at one punctured disk,
regular at the base point, capturing the disks that are close in `C¹` with exponential control on the ends.
Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in `exists_fredholm_chart_loopClose_puncturedDisk`. Then
there are a separable Banach space `E`, a Banach space `Z`, an open set `U ⊆ Λ × E`, a map
`F : Λ × E → Z` of class `C¹` on `U` and a point `(p₀, x₀) ∈ U` with `F (p₀, x₀) = 0` such that
* the derivative of `F` at `(p₀, x₀)` is onto and its partial derivative in `x` is Fredholm of negative
  index;
* for every `α > 0` there is `r₀ > 0` such that for every `0 < r ≤ r₀` and every neighbourhood `W` of
  `(p₀, x₀)` there is `ε > 0` such that every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`,
  `‖p - p₀‖ < ε` and `IsExpC1Close H r α ε Γ u Γ₀ u₀`, whose boundary loop in the parameter
  disk is uniformly `ε`-close to that of `u₀`, yields a zero `(p, x) ∈ W` of `F`. -/
theorem exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z) (x₀ : E),
      IsOpen U ∧ (p₀, x₀) ∈ U ∧ ContDiffOn ℝ 1 F U ∧ F (p₀, x₀) = 0 ∧
      (fderiv ℝ F (p₀, x₀)).range = ⊤ ∧
      ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0 ∧
      ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ W ∈ 𝓝 (p₀, x₀),
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
          ∃ x : E, (p, x) ∈ W ∧ F (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
