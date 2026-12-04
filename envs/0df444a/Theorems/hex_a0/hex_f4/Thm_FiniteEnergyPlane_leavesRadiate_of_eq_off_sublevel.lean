-- Prove2me | Theorems.hex_a0.hex_f4.Thm_FiniteEnergyPlane_leavesRadiate_of_eq_off_sublevel
-- name    : FiniteEnergyPlane.leavesRadiate_of_eq_off_sublevel
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.784288+00:00
-- url     : https://prove2.me/theorems/a0f4a86c-aab2-5851-8657-e181b726b7e2
-- title:
--   Radiating integral curves persist under a change of the field inside a sublevel set
-- statement:
--   Let $X,Y$ be vector fields on $\mathbb{C}$ with $Y$ of class $C^1$, let $Q:\mathbb{C}\to\mathbb{R}$ be $C^1$ and $q>0$, and let $z_0\in\mathbb{C}$. Assume that $N=\{Q\le q\}$ is compact and contained in the open unit disk $\mathring D$, that $Q(z_0)=0$ and $Y(z_0)=0$, that for every $z\in N\setminus\{z_0\}$
--   $$Q(z)>0,\qquad dQ(z)X(z)>0,\qquad dQ(z)Y(z)>0,$$
--   and that $X=Y$ on $\{Q\ge q\}$.
--
--   Suppose that every point $z\ne z_0$ of the closed unit disk $\overline D$ lies on an integral curve of $X$ issuing from $z_0$ and reaching the unit circle: there are $b\ge0$ and $\sigma:\mathbb{R}\to\mathbb{C}$ with $\sigma(0)=z$, $\sigma(\tau)\to z_0$ as $\tau\to-\infty$, $\sigma'=X(\sigma)$ on $(-\infty,b]$ (one-sided at $b$), $\sigma(\tau)\in\mathring D$ for $\tau<b$ and $|\sigma(b)|=1$. Then the same holds with $Y$ in place of $X$.
--
--   So the property that all leaves of a characteristic foliation issue from one point and reach the boundary circle is kept when the field is changed only inside a sublevel neighbourhood of that point on which both fields point outward.
--
--   **Formalization Note** The integral curve property is the unfolded form of `LeavesRadiateFrom` with `X` (resp. `Y`) in place of the characteristic field; derivatives are `HasDerivWithinAt σ _ (Set.Iic b) τ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Radiating leaves survive a change of the field inside a sublevel set. Let `X, Y` be vector fields
on `ℂ`, `Y` of class `C¹`, and let `Q` be `C¹` with `q > 0` such that `N = {Q ≤ q}` is compact and
contained in the open unit disk, `Q z₀ = 0`, `Y z₀ = 0`, `Q > 0` on `N \ {z₀}`, and the derivatives of
`Q` along `X` and along `Y` are positive on `N \ {z₀}`. If `X = Y` on `{Q ≥ q}` and every point
`z ≠ z₀` of the closed unit disk lies on an integral curve of `X` that issues from `z₀` and reaches the
unit circle (as in `LeavesRadiateFrom`), then the same holds for `Y`. -/
theorem leavesRadiate_of_eq_off_sublevel (X Y : ℂ → ℂ) (hY : ContDiff ℝ 1 Y) (Q : ℂ → ℝ)
    (hQ : ContDiff ℝ 1 Q) (q : ℝ) (hq : 0 < q) (z₀ : ℂ) (hN : IsCompact {z | Q z ≤ q})
    (hN1 : {z | Q z ≤ q} ⊆ ball 0 1) (hQ0 : Q z₀ = 0) (hY0 : Y z₀ = 0)
    (hpos : ∀ z, Q z ≤ q → z ≠ z₀ →
      0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧ 0 < fderiv ℝ Q z (Y z))
    (hXY : ∀ z, q ≤ Q z → X z = Y z)
    (hX : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (X (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1) :
    ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ z₀ → ∃ (σ : ℝ → ℂ) (b : ℝ), 0 ≤ b ∧ σ 0 = z ∧
      Tendsto σ atBot (𝓝 z₀) ∧ (∀ τ ≤ b, HasDerivWithinAt σ (Y (σ τ)) (Set.Iic b) τ) ∧
      (∀ τ < b, σ τ ∈ ball (0 : ℂ) 1) ∧ σ b ∈ sphere (0 : ℂ) 1 := by
  sorry

end FiniteEnergyPlane
