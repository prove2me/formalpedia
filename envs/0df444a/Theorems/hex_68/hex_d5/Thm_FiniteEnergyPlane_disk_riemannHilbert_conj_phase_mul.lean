-- Prove2me | Theorems.hex_68.hex_d5.Thm_FiniteEnergyPlane_disk_riemannHilbert_conj_phase_mul
-- name    : FiniteEnergyPlane.disk_riemannHilbert_conj_phase_mul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:22:21.681179+00:00
-- url     : https://prove2.me/theorems/68d5a2c3-11c2-495f-a84a-bf4552779238
-- title:
--   Phase normalization of a solution of the homogeneous disk Riemann-Hilbert problem
-- statement:
--   Let $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ be smooth and $1$-periodic, let $A$ be a smooth family of real-linear maps $\mathbb{C}\to\mathbb{C}$ on the closed unit disk $D$, and let $w$ be smooth on $D$ with
--   $$\partial_s w+i\,\partial_t w+A\,w=0 \text{ in the open disk},\qquad w(e^{2\pi i t})\in\mathbb{R}\,\varphi(t)\ \ (t\in\mathbb{R}).$$
--   Put $\Phi(z)=\varphi(\arg z/2\pi)$ and $g=\overline{\Phi}\,w$. Then
--   1. $g$ is smooth on $D\setminus\{0\}$;
--   2. $g$ is real on the unit circle;
--   3. for every $a>0$ there is $C$ with $|\partial_s g+i\,\partial_t g|\le C|g|$ at all points $z$ of the open disk with $|z|\ge a$.
--
--   This normalizes the totally real boundary condition $\mathbb{R}\varphi$ of the disk Riemann–Hilbert problem to the real axis while keeping a Cauchy–Riemann inequality, which is the form needed to reflect a solution across the unit circle.
--
--   **Formalization Note** The equation is written with `ds w z = fderiv ℝ w z 1` and `dt w z = fderiv ℝ w z Complex.I`; the boundary loop is `ccwLoop 1 t = e^{2πit}`, and the boundary condition is `∃ r : ℝ, w (ccwLoop 1 t) = r • φ t`. `arg` is Mathlib's `Complex.arg` with values in $(-\pi,\pi]$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Section 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Complex
open scoped ContDiff Real

/-- Multiplying a solution `w` of the disk Riemann–Hilbert problem by the conjugate of the angular
extension `Φ(z) = φ(arg z / 2π)` of the boundary loop: the product is smooth on the punctured closed
disk, real on the unit circle, and satisfies `|∂ₛg + i ∂ₜg| ≤ C |g|` on every annulus
`a ≤ |z| < 1`. -/
theorem disk_riemannHilbert_conj_phase_mul (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hper : Function.Periodic φ 1) (h0 : ∀ t, φ t ≠ 0) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = 0)
    (hbd : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z)
        (closedBall 0 1 \ {0}) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (starRingEnd ℂ (φ (arg z / (2 * π))) * w z).im = 0) ∧
      ∀ a > (0 : ℝ), ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, a ≤ ‖z‖ →
        ‖fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z 1 +
            Complex.I * fderiv ℝ (fun z => starRingEnd ℂ (φ (arg z / (2 * π))) * w z) z
              Complex.I‖ ≤
          C * ‖starRingEnd ℂ (φ (arg z / (2 * π))) * w z‖ := by
  sorry

end FiniteEnergyPlane
