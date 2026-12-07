-- Prove2me | Theorems.hex_a6.hex_08.Thm_FiniteEnergyPlane_exists_transverse_kernel_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_transverse_kernel_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:37:17.136476+00:00
-- url     : https://prove2.me/theorems/a6088418-b90f-576e-9d98-6802c2e904b0
-- title:
--   The linearization at an embedded holomorphic disk with boundary on a surface has a kernel element transverse to the disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$.
--
--   Then there is a vector field $\zeta$, smooth on $\bar D$, with $\zeta(e^{2\pi it})\in T_t$ for all $t$ and $L\zeta=0$ on $D$, such that for every $z\in\bar D$ the vector $\zeta(z)$ does not lie in the range of $Du_0(z)$.
--
--   Role: the tangent direction of the local one-parameter family of embedded holomorphic disks through $u_0$ in `FiniteEnergyPlane.exists_embeddedHoloDisk_family` (Hofer 1993, Theorem 17); transversality makes the family an immersion of $(-\varepsilon,\varepsilon)\times\bar D$.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`, and derivatives on $\bar D$ are `fderivWithin ℝ · (closedBall 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3 (proof of Theorem 17). Let `e` embed the disk of radius `ρ > 1` into `S` with exactly
one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Then the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, on smooth vector fields along `u₀`
tangent to `e` along the boundary, has a kernel element `ξ` that is transverse to `u₀` everywhere on the
closed unit disk: `ξ(z)` is not in the range of the derivative of `u₀` (within the closed disk) at any `z`. -/
theorem exists_transverse_kernel_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∉ Set.range (fderivWithin ℝ u₀ (closedBall 0 1) z) := by
  sorry

end FiniteEnergyPlane
