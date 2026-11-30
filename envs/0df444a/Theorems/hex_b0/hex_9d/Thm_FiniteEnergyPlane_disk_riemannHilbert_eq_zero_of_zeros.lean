-- Prove2me | Theorems.hex_b0.hex_9d.Thm_FiniteEnergyPlane_disk_riemannHilbert_eq_zero_of_zeros
-- name    : FiniteEnergyPlane.disk_riemannHilbert_eq_zero_of_zeros
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T13:14:00.472+00:00
-- url     : https://prove2.me/theorems/b09d46b7-fad6-5c9f-872e-9a0a3af2726a
-- title:
--   Homogeneous solutions of the disk boundary value problem with too many zeros vanish
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop of winding number $k\ge0$. For $f:D\to\mathbb{C}$, a solution for $f$ is a smooth $w:D\to\mathbb{C}$ with
--   $$\partial_sw+i\,\partial_tw+A\,w=f\ \text{ in the interior},\qquad w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)\ \text{ for all }t .$$
--   Let $w$ be a solution for $f=0$. Suppose $w$ vanishes at every point of a finite set $Z_1$ in the open disk and of a finite set $Z_2$ on the unit circle, where
--   $$2\,\#Z_1+\#Z_2>2k .$$
--   Then $w$ vanishes identically on $D$.
--
--   Role: bounds the number of zeros of a nonzero homogeneous solution in terms of the winding number of the boundary loop; for $k=0$ it says a homogeneous solution with a zero in $D$ is identically zero, and in general it bounds the dimension of the space of homogeneous solutions by $2k+1$.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, the winding number is `HasLoopWind`, $Z_1,Z_2$ are `Finset`s, and $e^{2\pi it}$ is `ccwLoop 1 t`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0` and `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`. Let `w` be a smooth solution on `D` of
`∂ₛw + i ∂ₜw + A w = 0` with `w(e^{2πit}) ∈ ℝ φ(t)`. If `w` vanishes at the points of a finite set
`Z₁` in the open disk and of a finite set `Z₂` on the unit circle with `2 #Z₁ + #Z₂ > 2k`, then
`w` vanishes identically on `D`. -/
theorem disk_riemannHilbert_eq_zero_of_zeros (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (w : ℂ → ℂ) (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t)
    (Z₁ Z₂ : Finset ℂ) (hZ₁ : ∀ z ∈ Z₁, z ∈ ball (0 : ℂ) 1) (hZ₂ : ∀ z ∈ Z₂, z ∈ sphere (0 : ℂ) 1)
    (hcard : 2 * k < 2 * Z₁.card + Z₂.card) (hzero : ∀ z ∈ Z₁ ∪ Z₂, w z = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0 := by
  sorry

end FiniteEnergyPlane
