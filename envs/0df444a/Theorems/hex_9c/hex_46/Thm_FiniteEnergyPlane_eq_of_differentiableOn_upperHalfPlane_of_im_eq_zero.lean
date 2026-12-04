-- Prove2me | Theorems.hex_9c.hex_46.Thm_FiniteEnergyPlane_eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero
-- name    : FiniteEnergyPlane.eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T17:53:54.313472+00:00
-- url     : https://prove2.me/theorems/9c4606c0-5a27-55d4-a551-f9d62a9bb121
-- title:
--   Bounded holomorphic functions on the upper half-plane with real boundary values are constant
-- statement:
--   Let $h:\mathbb{C}\to\mathbb{C}$ be holomorphic on the open upper half-plane $\{\operatorname{Im} z>0\}$, continuous on the closed upper half-plane $\{\operatorname{Im} z\ge 0\}$, and bounded there: $|h(z)|\le C$ for $\operatorname{Im} z>0$. Suppose $h(x)\in\mathbb{R}$ for every real $x$. Then $h$ is constant on the closed upper half-plane.
--
--   Role: a Liouville-type theorem for the half-plane, used to classify bounded holomorphic data on half-planes with real (or, after multiplication by $i$, imaginary) boundary values, e.g. the gradients of harmonic functions vanishing on the boundary.
--
--   **Formalization Note** The half-planes are `{z | 0 < z.im}` and `{z | 0 ≤ z.im}`; "real on $\mathbb{R}$" is `∀ x : ℝ, (h x).im = 0`. No boundedness is assumed on the real axis itself.
-- source:
--   Standard complex analysis (half-plane Liouville theorem)

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace FiniteEnergyPlane

/-- A bounded holomorphic function on the open upper half-plane that extends continuously to the
closed upper half-plane with real values on the real axis is constant. Let `h` be complex
differentiable on `{0 < Im z}`, continuous on `{0 ≤ Im z}`, bounded by `C` on `{0 < Im z}`, and
real on `ℝ`. Then `h` is constant on the closed upper half-plane. -/
theorem eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hc : ContinuousOn h {z | 0 ≤ z.im}) (C : ℝ)
    (hb : ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) (hreal : ∀ x : ℝ, (h x).im = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → h z₁ = h z₂ := by
  sorry

end FiniteEnergyPlane
