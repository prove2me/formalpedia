-- Prove2me | Theorems.hex_57.hex_86.Thm_FiniteEnergyPlane_endCoord_expClose_tail_of_close_puncturedDisk
-- name    : FiniteEnergyPlane.endCoord_expClose_tail_of_close_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:04:59.027513+00:00
-- url     : https://prove2.me/theorems/5786059a-37d9-5d5c-9de7-cff8fca45413
-- title:
--   Punctured disks close to a fixed embedded punctured disk have ends exponentially $C^1$-close to the shifted base ends far out
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic. Suppose every periodic Reeb orbit of period at most $C$ is nondegenerate with $\mu_{CZ}\ge3$. Let $\Lambda$ be a separable real Banach space, $\delta>0$ and $p\mapsto J_p$ a family of complex structures on $\xi$ such that $J_p$ is $d\lambda_0$-compatible for $\|p\|<\delta$ and $(p,y)\mapsto J_p(y)$ is $C^\infty$.
--
--   Call $(p,\Gamma,u)$ a *bad disk* if $\|p\|<\delta$ and $u$ is an embedded punctured $\tilde J_p$-holomorphic disk with boundary loop in $e(B_\rho)$ winding once around $e(z_0)$, with $\int u^*d\lambda>0$ and a nonempty set $\Gamma$ of punctures, each negative and asymptotic to a periodic Reeb orbit of period at most $C$. Fix a bad disk $(p_0,\Gamma_0,u_0)$.
--
--   Write $\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^4$ for the symplectization coordinate and the radial projection to $S$, with the product metric. A bad disk $(p,\Gamma,u)$ is *$\eta$-close* to $(p_0,\Gamma_0,u_0)$ if $\|p-p_0\|<\eta$; there is a bijection $\sigma:\Gamma\to\Gamma_0$ with $|z-\sigma(z)|<\eta$ for all $z\in\Gamma$ such that for every $z\in\Gamma$ and all $(\tau,t)$ with $e^{-2\pi\tau}<2\eta$,
--   $$\operatorname{dist}\big(\varphi(u(z+e^{-2\pi(\tau+it)})),\ \varphi(u_0(\sigma(z)+e^{-2\pi(\tau+it)}))\big)<\eta;$$
--   and $\operatorname{dist}(\varphi(u(z)),\varphi(u_0(z)))<\eta$ at every point $z$ of the closed unit disk whose distance to $\Gamma\cup\Gamma_0$ is at least $\eta$.
--
--   Then there is $\alpha>0$ such that for every $\varepsilon'>0$ there is $S\in\mathbb{R}$ such that for every $\kappa>0$ there is $\varepsilon>0$ with the following property. Let $(p,\Gamma,u)$ be a bad disk that is $\eta$-close to $(p_0,\Gamma_0,u_0)$, for some $0<\eta\le\varepsilon$, through a given bijection $\sigma:\Gamma\to\Gamma_0$. Then for every $z\in\Gamma$ there is a shift $c\in\mathbb{R}^2$ of the cylindrical coordinates with $\|c\|<\kappa$ such that, writing $\Phi_z(s,t)=\varphi(u(z+e^{-2\pi(s+it)}))$ and $\Phi^0_{\sigma(z)}$ likewise for $u_0$ at $\sigma(z)$,
--   $$\operatorname{dist}\big(\Phi_z(q),\Phi^0_{\sigma(z)}(q+c)\big)\le\varepsilon'e^{-\alpha s}\quad\text{and}\quad\big\|D\Phi_z(q)-D\big(\Phi^0_{\sigma(z)}(\cdot+c)\big)(q)\big\|\le\varepsilon'e^{-\alpha s}$$
--   at every $q=(s,t)$ with $s\ge S$.
--
--   Role: the tail part of the end estimate `FiniteEnergyPlane.isExpC1Close_ends_of_close_puncturedDisk`, in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999); the rate $\alpha$ and the threshold $S$ depend only on the fixed disk, uniformly over all nearby bad disks.
--
--   **Formalization Note** The hypotheses are word for word those of `FiniteEnergyPlane.exists_fredholm_chart_puncturedDisk`: `IsStrictlyStarShapedLevel`, `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsDiskCurve` (with $A=B_\rho$), `IsEmbeddedOnDisk`, `dlambdaEnergy` on the open unit disk minus the punctures, `IsNondegenerateEnd` along `cylEndAt z` with sign $-1$ over some `ReebOrbit` $Q$ with `Q.T ≤ C`, $\mu_{CZ}\ge3$ as `ReebOrbit.IsCZAtLeast 3`, `IsCompatibleXiStructure` and `ContDiff ℝ ∞` of `(p, y) ↦ J p y`. In the formal statement $\varphi(y)$ is `(aCoord H y, proj H y)` in `ℝ × V 1` (sup metric), the point $z+e^{-2\pi(\tau+it)}$ is `cylEndAt z τ t`, the bijection is an `Equiv` between the Finsets coerced to types, and the distance from $z$ to $\Gamma\cup\Gamma_0$ being at least $\eta$ is written `∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w`. Here $\sigma$ is a universally quantified hypothesis argument, $\Phi_z$ is `endCoord H u z`, the derivatives are `fderiv ℝ` on `ℝ × ℝ`, and $\|c\|$ is the sup norm on `ℝ × ℝ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11, the tails of the ends: setting, family
`p ↦ J p`, base disk `(p₀, Γ₀, u₀)` and `η`-closeness with a given bijection `σ : Γ ≃ Γ₀`, as in
`isExpC1Close_ends_of_close_puncturedDisk`. There is `α > 0` such that for every `ε' > 0` there is `S`
such that for every `κ > 0` there is `ε > 0` with the following property. For every disk `u` of the same
kind for `J̃ p`, with `‖p‖ < δ`, that is `η`-close to `(p₀, Γ₀, u₀)` through `σ` for some `0 < η ≤ ε`, and
every puncture `z ∈ Γ`, there is a shift `c` of the cylindrical coordinates with `‖c‖ < κ` such that the
end of `u` at `z` and the end of `u₀` at `σ z` shifted by `c`, and their first derivatives, differ by at
most `ε' e^{-α s}` at every `(s, t)` with `s ≥ S`. -/
theorem endCoord_expClose_tail_of_close_puncturedDisk (H : V 1 → ℝ)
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
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε' : ℝ, 0 < ε' → ∃ S : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, S ≤ q.1 →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) := by
  sorry

end FiniteEnergyPlane
