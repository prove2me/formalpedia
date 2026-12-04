-- Prove2me | Theorems.hex_9a.hex_14.Thm_FiniteEnergyPlane_eq_zero_of_harmonicOnNhd_strip
-- name    : FiniteEnergyPlane.eq_zero_of_harmonicOnNhd_strip
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:45:42.014845+00:00
-- url     : https://prove2.me/theorems/9a14eda6-7b45-5598-90bc-f91c608d62d2
-- title:
--   A harmonic function on a strip vanishing on both edges with bounded gradient is zero
-- statement:
--   Let $\Sigma=\{z\in\mathbb{C}:0\le\operatorname{Im}z\le\pi\}$ be the closed strip and $\mathring\Sigma$ the open one. Let $a:\mathbb{C}\to\mathbb{R}$ be $C^1$ on $\Sigma$ and harmonic on $\mathring\Sigma$, with
--   $$a(x)=0,\qquad a(x+i\pi)=0\qquad(x\in\mathbb{R}),$$
--   and $\|Da(z)\|\le C$ for $z\in\mathring\Sigma$. Then $a=0$ on $\Sigma$.
--
--   Role: a Liouville-type uniqueness statement for harmonic functions on a strip with Dirichlet data on both edges; the strip counterpart of `FiniteEnergyPlane.exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane`. It is used for the $\mathbb{R}$-coordinate of pseudoholomorphic strips with boundary on a level set.
--
--   **Formalization Note** $C^1$ on $\Sigma$ is `ContDiffOn ℝ 1 a {z | 0 ≤ z.im ∧ z.im ≤ π}`; harmonic is `InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im ∧ z.im < π}`; $Da$ is `fderiv ℝ a`.
-- source:
--   Elementary; used in H. Hofer, Invent. Math. 114 (1993), proof of Theorem 32

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open scoped ContDiff Real

/-- A harmonic function on the strip `{0 < Im z < π}` with bounded gradient, `C¹` up to both edges
and vanishing on both edges, is identically zero. Let `a : ℂ → ℝ` be `C¹` on the closed strip
`{0 ≤ Im z ≤ π}`, harmonic on the open strip, with `a x = a (x + iπ) = 0` for real `x` and
`‖Da(z)‖ ≤ C` on the open strip. Then `a = 0` on the closed strip. -/
theorem eq_zero_of_harmonicOnNhd_strip (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im ∧ z.im < π})
    (h0 : ∀ x : ℝ, a x = 0 ∧ a (x + π * Complex.I) = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → z.im < π → ‖fderiv ℝ a z‖ ≤ C) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → a z = 0 := by
  sorry

end FiniteEnergyPlane
