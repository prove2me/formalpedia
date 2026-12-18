-- Prove2me | Theorems.hex_8f.hex_cd.Thm_FiniteEnergyPlane_exists_norm_fderiv_symplCoord_mul_norm_le
-- name    : FiniteEnergyPlane.exists_norm_fderiv_symplCoord_mul_norm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:22:16.763353+00:00
-- url     : https://prove2.me/theorems/8fcdccf5-52d8-5638-a786-65e0daceb037
-- title:
--   The symplectization coordinates have derivative of order one over the norm
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level. Every $y\neq0$ is uniquely $y=e^{2a}x$ with $a\in\mathbb{R}$ and $x\in S$; write $\sigma(y)=(a,x)\in\mathbb{R}\times\mathbb{R}^{2n+2}$ for these symplectization coordinates. Then there is a constant $K$ such that
--   $$\|D\sigma(y)\|\,\|y\|\le K\qquad\text{for all }y\neq0.$$
--
--   Role: a uniform bound for the inverse of the identification $\mathbb{R}\times S\cong\mathbb{R}^{2n+2}\setminus\{0\}$ after scaling; used to compare derivatives in $\mathbb{R}^{2n+2}$ with derivatives in symplectization coordinates near the punctures in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $\sigma$ is `fun z : V n => (aCoord H z, proj H z)`, $S$ strictly star-shaped is `IsStrictlyStarShapedLevel H`, $D$ is `fderiv ℝ` and the norm on $\mathbb{R}\times\mathbb{R}^{2n+2}$ is the max norm.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The derivative of the symplectization coordinates `y ↦ (a, x)`, `y = e^{2a} x` with `x ∈ S`,
is `O(‖y‖⁻¹)` on `y ≠ 0`. -/
theorem exists_norm_fderiv_symplCoord_mul_norm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ K : ℝ, ∀ y : V n, y ≠ 0 → ‖fderiv ℝ (fun z : V n => (aCoord H z, proj H z)) y‖ * ‖y‖ ≤ K := by
  sorry

end FiniteEnergyPlane
