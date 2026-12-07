-- Prove2me | Theorems.hex_72.hex_3d.Thm_FiniteEnergyPlane_exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:52:30.764571+00:00
-- url     : https://prove2.me/theorems/723d0c62-c8c9-5f8d-8e07-311ca94d46a6
-- title:
--   The linearized kernel at an embedded holomorphic disk lies in a four-dimensional span
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field vanishes only at $z_0$, which is positive and nicely elliptic, and let $r<\rho$. Let $u$ be an embedded $\tilde J$-holomorphic disk whose boundary loop is $t\mapsto e(c_0(t))$ with $c_0$ in $B_r$ and $c_0-z_0$ of winding number $1$.
--
--   Write
--   $$L\xi=\frac{d}{d\tau}\Big|_{\tau=0}\big(\partial_s+\tilde J\,\partial_t\big)(u+\tau\xi)$$
--   for the linearization at $u$, and call $\kappa:\mathbb{C}\to\mathbb{R}^4$ a *kernel field* if $\kappa$ is smooth on the closed unit disk $\bar D$, $\kappa(e^{2\pi it})$ is tangent to $e$ at $c_0(t)$ for every $t$, and $L\kappa=0$ on the open unit disk.
--
--   Then there is a map $\kappa_3:\mathbb{C}\to\mathbb{R}^4$ such that every kernel field $\kappa$ is, on $\bar D$, a real linear combination
--   $$\kappa=a_0\,Du\cdot X_0+a_1\,Du\cdot X_1+a_2\,Du\cdot X_2+a_3\,\kappa_3,$$
--   where $X_0(z)=1-z^2$, $X_1(z)=i(1+z^2)$, $X_2(z)=iz$ are the infinitesimal automorphisms of the disk and $Du$ is the derivative of $u$ within $\bar D$.
--
--   Role: the kernel of the linearized Cauchy–Riemann operator at $u$ with totally real boundary condition on $e$ is at most four-dimensional, three directions coming from reparametrizations of $u$. Used in `FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk` (Hofer 1993, Theorem 18).
--
--   **Formalization Note** Kernel fields are written exactly as in `FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel`: `ContDiffOn ℝ ∞ κ (closedBall 0 1)`, `κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))` and `deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0` on `ball 0 1`. The boundary loop is given as `hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀`. The combination is `∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall 0 1, κ z = ∑ j, a j • F j z` with `F = ![fun z => fderivWithin ℝ u (closedBall 0 1) z (1 - z ^ 2), …, κ₃]`. The hypotheses are those of `FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one characteristic
zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk whose
boundary loop is `t ↦ e (c₀ t)` with `c₀` in `{|z| < r}`, `r < ρ`, winding once around `z₀`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃ ∂ₜ)(u + τ ξ)`. Then there is a map `κ₃` such that every `κ` smooth on the closed
unit disk `D̄`, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with `L κ = 0` on the open
disk, is on `D̄` a real linear combination of `Du · X₀`, `Du · X₁`, `Du · X₂` and `κ₃`, where
`X₀ = 1 - z²`, `X₁ = i (1 + z²)`, `X₂ = i z` and `Du` is the derivative within `D̄`. -/
theorem exists_linearizationKernel_subset_span_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) :
    ∃ κ₃ : ℂ → V 1, ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      ∃ a : Fin 4 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, κ z = ∑ j, a j •
        ![fun z => fderivWithin ℝ u (closedBall 0 1) z (1 - z ^ 2),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * (1 + z ^ 2)),
          fun z => fderivWithin ℝ u (closedBall 0 1) z (Complex.I * z), κ₃] j z := by
  sorry

end FiniteEnergyPlane
