-- Prove2me | Theorems.hex_5a.hex_b8.Thm_FiniteEnergyPlane_exists_chart_margin_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_chart_margin_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:36:00.262304+00:00
-- url     : https://prove2.me/theorems/5ab81a4f-418e-538c-9e26-a0743eee6590
-- title:
--   Uniform margins for a boundary chart around an embedded holomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J_0$ a smooth $d\lambda_0$-compatible complex structure on the contact planes, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$. Let $r>0$ and let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be smooth on $\Sigma=\bar D\times B_r(0)$ with $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$, and with $\Phi(e^{2\pi it},v)\in e(D)$ for all $t$ and all $v\in T_t$ with $|v|<r$.
--
--   Then there are $0<\delta<r$ and a compact set $K\subseteq B_\rho$ with $z_0\notin K$ such that:
--   * for every $z\in\bar D$ and every $v$ with $|v|\le\delta$: $\Phi(z,v)\neq0$, and the partial derivative $w\mapsto D\Phi(z,v)(0,w)$ (derivative within $\Sigma$) is bijective;
--   * for every $t$ and every $v\in T_t$ with $|v|\le\delta$: $\Phi(e^{2\pi it},v)\in e(K)$.
--
--   Role: an input of `FiniteEnergyPlane.exists_holo_chart_section_of_geometric_residuals` (a holomorphic disk with boundary on $e$ from approximate solutions in a boundary chart).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`, $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`, and the partial derivative within $\Sigma$ is `(fderivWithin ℝ Φ (closedBall 0 1 ×ˢ ball 0 r) (z, v)).comp (ContinuousLinearMap.inr ℝ ℂ (V 1))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform margins for a fibrewise chart along an embedded holomorphic disk. Setting as in
`FiniteEnergyPlane.exists_holo_chart_section_of_geometric_residuals`: `u₀` is an embedded
`J₀`-holomorphic disk with boundary loop `e ∘ c₀`, and `Φ` is smooth on
`S = closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`Φ (e^{2πit}, v) ∈ e(D)` for `v` tangent to `e` at `c₀ t` with `‖v‖ < r`. Then there are `δ ∈ (0, r)`
and a compact set `K` in the disk of radius `ρ` not containing `z₀` such that for every `z` in the
closed unit disk and every `v` with `‖v‖ ≤ δ`: `Φ (z, v) ≠ 0`, and the partial derivative of `Φ` in the
`v`-direction at `(z, v)` (within `S`) is bijective; and for every `t` and every `v` tangent to `e` at
`c₀ t` with `‖v‖ ≤ δ`, `Φ (e^{2πit}, v) ∈ e(K)`. -/
theorem exists_chart_margin_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 ρ ∧ z₀ ∉ K ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 ∧
        Function.Bijective
          ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) (z, v)).comp
            (ContinuousLinearMap.inr ℝ ℂ (V 1)))) ∧
      ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ ≤ δ → Φ (ccwLoop 1 t, v) ∈ e '' K := by
  sorry

end FiniteEnergyPlane
