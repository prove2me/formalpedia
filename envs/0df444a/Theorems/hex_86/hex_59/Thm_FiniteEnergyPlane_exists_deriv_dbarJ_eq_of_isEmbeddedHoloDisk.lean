-- Prove2me | Theorems.hex_86.hex_59.Thm_FiniteEnergyPlane_exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:04:17.826253+00:00
-- url     : https://prove2.me/theorems/8659c16c-1dde-5952-8dc2-b7ff95e75432
-- title:
--   The linearized Cauchy-Riemann operator at an embedded holomorphic disk with boundary on a disk in S is onto
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$.
--
--   For a vector field $\xi:\bar D\to\mathbb{R}^4$ along $u_0$ put
--   $$L\xi(z)=\frac{d}{d\tau}\Big|_{\tau=0}\Big(\partial_s(u_0+\tau\xi)+\tilde J_0(u_0+\tau\xi)\,\partial_t(u_0+\tau\xi)\Big)(z),\qquad z\in D,$$
--   the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. Then for every $f:\bar D\to\mathbb{R}^4$ smooth on $\bar D$ there is $\xi$ smooth on $\bar D$ with
--   $$\xi(e^{2\pi it})\in T_{c_0(t)}e:=De(c_0(t))\,\mathbb{R}^2\quad\text{for all }t,\qquad L\xi=f\ \text{ on } D.$$
--
--   Role: the linear input for the local theory of embedded holomorphic disks with boundary on a disk in $S$ near an elliptic point; it is the hypothesis of `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and the operator $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`; the linearization is `deriv` in $\tau$ at $0$ of `dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and the tangent plane of $e$ at $c_0(t)$ is `Set.range (fderiv ℝ e (c₀ t))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3, Theorem 17. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one
characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Then the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, acting on vector fields `ξ` along
`u₀` that are tangent to the surface `e` along the boundary, is onto at the smooth level: every `f` smooth
on the closed unit disk is the linearization applied to some `ξ` smooth on the closed unit disk with
`ξ (e^{2πit})` tangent to `e` at `c₀ t`. -/
theorem exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (f : ℂ → V 1)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z := by
  sorry

end FiniteEnergyPlane
