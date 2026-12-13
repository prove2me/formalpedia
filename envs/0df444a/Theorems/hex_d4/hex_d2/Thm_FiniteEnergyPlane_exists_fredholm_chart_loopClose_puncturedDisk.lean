-- Prove2me | Theorems.hex_d4.hex_d2.Thm_FiniteEnergyPlane_exists_fredholm_chart_loopClose_puncturedDisk
-- name    : FiniteEnergyPlane.exists_fredholm_chart_loopClose_puncturedDisk
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-13T22:28:10.755758+00:00
-- url     : https://prove2.me/theorems/d4d27a7a-ed97-5b47-b867-34134ad84cf1
-- title:
--   A local Fredholm chart of negative index around an embedded punctured disk, capturing all nearby punctured disks with close boundary loops over a Banach family of compatible structures
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$, $p\mapsto J_p$ and $\delta$ be as in `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family`: $J_p$ is a smooth $d\lambda_0$-compatible complex structure on $\xi$ for $\|p\|<\delta$, $(p,y)\mapsto J_p(y)$ is $C^\infty$, and at every $\|p\|<\delta$ the parameter derivatives $\partial_qJ_p$ approximate, uniformly on $S$ and on $\xi$, every smooth field tangent to the compatible structures at $J_p$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$.
--
--   For $\eta>0$ and triples $b=(p,\Gamma,u)$, $s=(p_0,\Gamma_0,u_0)$, write $\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^4$ for the symplectization coordinate and the radial projection to $S$, with the product metric. Say that $b$ is *$\eta$-close* to $s$ if
--
--   1. $\|p-p_0\|<\eta$;
--   2. there is a bijection $\sigma:\Gamma\to\Gamma_0$ with $|z-\sigma(z)|<\eta$ for all $z\in\Gamma$, such that for every $z\in\Gamma$ and all $(\tau,t)$ with $e^{-2\pi\tau}<2\eta$,
--   $$\operatorname{dist}\big(\varphi(u(z+e^{-2\pi(\tau+it)})),\ \varphi(u_0(\sigma(z)+e^{-2\pi(\tau+it)}))\big)<\eta;$$
--   3. $\operatorname{dist}(\varphi(u(z)),\varphi(u_0(z)))<\eta$ at every point $z$ of the closed unit disk whose distance to $\Gamma\cup\Gamma_0$ is at least $\eta$.
--   4. the boundary loops are uniformly $\eta$-close in the parameter plane: writing $u(e^{2\pi it})=e(c(t))$ and $u_0(e^{2\pi it})=e(c_0(t))$ with $c(t),c_0(t)\in B_\rho$, we have $|c(t)-c_0(t)|<\eta$ for all $t\in\mathbb{R}$.
--
--   Fix a bad disk $(p_0,\Gamma_0,u_0)$. Then there are a separable real Banach space $E$, a real Banach space $Z$, an open set $U\subseteq\Lambda\times E$ and a map $F:\Lambda\times E\to Z$ of class $C^1$ on $U$ such that:
--
--   - at every zero $(p,x)\in U$ of $F$, the derivative $DF(p,x)$ is onto and the partial derivative $D_xF(p,x)$ is Fredholm of negative index;
--   - there is $\varepsilon>0$ such that for every $0<\eta\le\varepsilon$, every bad disk $(p,\Gamma,u)$ that is $\eta$-close to $(p_0,\Gamma_0,u_0)$ yields some $x\in E$ with $(p,x)\in U$ and $F(p,x)=0$.
--
--   Role: the local part of the Fredholm description, with negative index, of the punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999), over a Banach family of compatible structures; used for `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family`.
--
--   **Formalization Note** The hypotheses on $S$, $e$, $z_0$, $C$, the family and the bad-disk conditions are word for word those of `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk_of_family`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure`, `ContDiff ℝ ∞` of `(p, y) ↦ J p y`, and the density hypothesis with `fderiv ℝ (fun p' => J p' x) p q`. The Banach spaces are types in `Type`; Fredholm is `ContinuousLinearMap.IsFredholm`, the index is `FredholmBanach.index`, $D_xF$ is `(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)` and "onto" is `(fderiv ℝ F q).range = ⊤`. In the formal statement $\varphi(y)$ is `(aCoord H y, proj H y)` in `ℝ × V 1` (sup metric), the point $z+e^{-2\pi(\tau+it)}$ is `cylEndAt z τ t`, the bijection is an `Equiv` between the Finsets coerced to types, and the distance from $z$ to $\Gamma\cup\Gamma_0$ being at least $\eta$ is written `∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w`. Closeness of the boundary loops is the hypothesis `∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧ HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η` (`HasDiskBoundary` is the boundary clause of `IsDiskCurve`; such loops are unique because `e` is injective on `ball 0 ρ`).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11, Theorem 1.15 and Lemma 11.1; U. Hryniewicz, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, Theorem 3.6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a local Fredholm chart around one punctured
disk. Setting and family `p ↦ J p` as in `exists_fredholm_cover_puncturedDisk_of_family`. Fix `p₀` with
`‖p₀‖ < δ` and an embedded punctured `J̃ p₀`-holomorphic disk `u₀` with boundary on `e`, winding once around
`e z₀`, with `∫ u₀*dλ > 0` and a nonempty set `Γ₀` of punctures, all negative and asymptotic to orbits of
period at most `C`. Then there are a separable Banach space `E`, a Banach space `Z`, an open set
`U ⊆ Λ × E` and a `C¹` map `F : Λ × E → Z` such that:
* at every zero `(p, x) ∈ U` of `F`, the derivative of `F` is onto and its partial derivative in `x` is
  Fredholm of negative index;
* for some `ε > 0` and every `0 < η ≤ ε`, every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`,
  that is `η`-close to `(p₀, Γ₀, u₀)` yields a zero `(p, x) ∈ U` of `F`. Here, writing
  `φ y = (aCoord H y, proj H y) ∈ ℝ × V 1`, `η`-close means: `‖p - p₀‖ < η`; some bijection `σ : Γ ≃ Γ₀`
  moves each puncture by less than `η` and, at each `z ∈ Γ`,
  `dist (φ (u (cylEndAt z s t))) (φ (u₀ (cylEndAt (σ z) s t))) < η` whenever `e^{-2πs} < 2η`; and
  `dist (φ (u z)) (φ (u₀ z)) < η` at every point `z` of the closed unit disk at distance at least `η`
  from `Γ ∪ Γ₀`; and the boundary loops are uniformly `η`-close in the parameter plane: the loops `c`, `c₀`
  with `u (e^{2πit}) = e (c t)` and `u₀ (e^{2πit}) = e (c₀ t)` given by `IsDiskCurve` satisfy
  `dist (c t) (c₀ t) < η` for all `t`. -/
theorem exists_fredholm_chart_loopClose_puncturedDisk (H : V 1 → ℝ)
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
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z),
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
      (∀ q ∈ U, F q = 0 →
        (fderiv ℝ F q).range = ⊤ ∧
          ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < η →
        (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
          ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
            dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
              (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
        (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
          dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
        ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
