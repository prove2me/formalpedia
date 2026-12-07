-- Prove2me | Theorems.hex_a1.hex_a9.Thm_FiniteEnergyPlane_sobolevNorm_two_le_linearization
-- name    : FiniteEnergyPlane.sobolevNorm_two_le_linearization
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T21:21:55.404876+00:00
-- url     : https://prove2.me/theorems/a1a9d8ba-8ed8-5263-b500-8b4919c73d2f
-- title:
--   W^{2,p} a priori estimate for the linearized Cauchy-Riemann operator at an embedded holomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk. Let $2<p<\infty$.
--
--   Then there is a constant $C\ge0$ such that every field $\xi$ smooth on $\bar D$ with $\xi(e^{2\pi it})\in T_t$ for all $t$ and $L\xi=g$ on $D$ satisfies
--   $$\|\xi\|_{W^{2,p}(D)}\le C\big(\|g\|_{W^{1,p}(D)}+\|\xi\|_{L^p(D)}\big).$$
--
--   Role: an a priori estimate for the linearized Cauchy–Riemann operator at an embedded holomorphic disk with totally real boundary condition; one of the inputs of `FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel`.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. The Sobolev norm is `DbarRegularity.sobolevNorm k p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`). The $L^p$ norm is `eLpNorm ξ p (volume.restrict (ball 0 1))`; `g` is only constrained on the open disk.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`, and `2 < p < ∞`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)`. There is a constant `C` such that every `ξ` smooth on the
closed unit disk, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L ξ = g` on the
open disk `D` satisfies `‖ξ‖_{W^{2,p}(D)} ≤ C (‖g‖_{W^{1,p}(D)} + ‖ξ‖_{L^p(D)})`. -/
theorem sobolevNorm_two_le_linearization (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ ξ g : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) →
      (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = g z) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) g + eLpNorm ξ p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
