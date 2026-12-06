-- Prove2me | Theorems.hex_6c.hex_3c.Thm_FiniteEnergyPlane_exists_boundary_chart_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:55:32.819317+00:00
-- url     : https://prove2.me/theorems/6c3cdd46-888b-5d3e-b994-57a296951d66
-- title:
--   Smooth charts around an embedded holomorphic disk that carry boundary tangent vectors into the spanning disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   Then there are $r>0$, $K\ge0$, a map $\Phi:\bar D\times B_r(0)\to\mathbb{R}^4$ smooth on $\bar D\times B_r(0)$ and a continuous $\gamma:\mathbb{R}\times\mathbb{R}^4\to\mathbb{C}$ such that
--   * $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for all $z\in\bar D$;
--   * $|\gamma(t,v)-c_0(t)|\le K|v|$ for all $t,v$;
--   * for every $t$ and every $v\in T_t$ with $|v|<r$: $\gamma(t,v)\in D$ and $\Phi(e^{2\pi it},v)=e(\gamma(t,v))$;
--   * for every $\xi$ smooth on $\bar D$ with $|\xi|<r$ on $\bar D$, the map $u_\xi(z)=\Phi(z,\xi(z))$ is smooth on $\bar D$ and, for all $z\in\bar D$,
--   $$|u_\xi(z)-u_0(z)|\le K|\xi(z)|,\qquad \|Du_\xi(z)-Du_0(z)\|\le K\big(|\xi(z)|+\|D\xi(z)\|\big).$$
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto` (holomorphic disks with boundary on $e$ for all $J$ close to $J_0$); it parametrizes maps near $u_0$ whose boundary lies on the surface $e$ by vector fields along $u_0$ tangent to $e$ at the boundary.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. The chart is `Φ : ℂ × V 1 → V 1`, smooth on `closedBall 0 1 ×ˢ ball 0 r`, and $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`. Derivatives on $\bar D$ are `fderivWithin ℝ · (closedBall 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`. There is a smooth family of local
charts `v ↦ Φ (z, v)` around `u₀ z`, `z` in the closed unit disk and `v` in the ball of radius `r`, with
`Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity, that carries vectors tangent to the surface
`e` at the boundary into the surface: for `v` tangent to `e` at `c₀ t` and `‖v‖ < r`,
`Φ (e^{2πit}, v) = e (γ t v)` with `γ t v` in the open unit disk, where `γ` is continuous,
`γ t 0 = c₀ t` and `‖γ t v - c₀ t‖ ≤ K ‖v‖`. Moreover composing with a smooth field `ξ` with
`‖ξ‖ < r` gives a map smooth on the closed disk whose distance to `u₀` is at most `K ‖ξ‖` and whose
derivative (within the closed disk) differs from that of `u₀` by at most `K (‖ξ‖ + ‖Dξ‖)` pointwise. -/
theorem exists_boundary_chart_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K : ℝ) (Φ : ℂ × V 1 → V 1) (γ : ℝ → V 1 → ℂ), 0 < r ∧ 0 ≤ K ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      Continuous (fun q : ℝ × V 1 => γ q.1 q.2) ∧
      (∀ t v, ‖γ t v - c₀ t‖ ≤ K * ‖v‖) ∧
      (∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
        γ t v ∈ ball (0 : ℂ) 1 ∧ Φ (ccwLoop 1 t, v) = e (γ t v)) ∧
      ∀ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r) →
        ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (z, ξ z) - u₀ z‖ ≤ K * ‖ξ z‖ ∧
          ‖fderivWithin ℝ (fun w => Φ (w, ξ w)) (closedBall 0 1) z -
              fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤
            K * (‖ξ z‖ + ‖fderivWithin ℝ ξ (closedBall 0 1) z‖) := by
  sorry

end FiniteEnergyPlane
