-- Prove2me | Theorems.hex_c5.hex_5f.Thm_FiniteEnergyPlane_fderivWithin_mobius_sub_mem
-- name    : FiniteEnergyPlane.fderivWithin_mobius_sub_mem
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:37:19.254481+00:00
-- url     : https://prove2.me/theorems/c55f9bec-93de-5353-8d4b-bc6c59da3e18
-- title:
--   Derivatives along disk-automorphism fields preserve a real boundary condition on the circle
-- statement:
--   Let $c\in\mathbb{C}\setminus\{0\}$, $k\in\mathbb{Z}$, $a\in\mathbb{C}$, and let $w:\mathbb{C}\to\mathbb{C}$ be $C^1$ on the closed unit disk $\bar D$ with
--   $$w(e^{2\pi it})\in\mathbb{R}\,c\,e^{2\pi ikt}\quad\text{for all }t\in\mathbb{R}.$$
--   Let $Dw$ denote the derivative of $w$ within $\bar D$. Then the function
--   $$u(z)=Dw(z)\big(a-\bar a z^2\big)-k\,(a\bar z-\bar a z)\,w(z)$$
--   satisfies the same boundary condition: $u(e^{2\pi it})\in\mathbb{R}\,c\,e^{2\pi ikt}$ for all $t$.
--
--   Role: derivatives of $w$ along the vector fields $z\mapsto a-\bar az^2$ (tangent to the unit circle), corrected by a zeroth-order term, stay in the class of functions with this totally real boundary condition, so boundary estimates for that class apply to them.
--
--   **Formalization Note** $Dw(z)$ is `fderivWithin ℝ w (closedBall 0 1) z`, $e^{2\pi it}$ is `ccwLoop 1 t`, and the boundary condition reads `∃ s : ℝ, … = s • (c * ccwLoop 1 t ^ k)`.
-- source:
--   Elementary; used for the W^{2,p} boundary estimate of H. Hofer, Invent. Math. 114 (1993), § 3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff ComplexConjugate

/-- Let `c ≠ 0`, `k ∈ ℤ`, `a ∈ ℂ`, and let `w` be `C¹` on the closed unit disk `D̄` with
`w(e^{2πit}) ∈ ℝ c e^{2πikt}`. With `Dw` the derivative within `D̄`, the function
`u(z) = Dw(z)(a - ā z²) - k (a z̄ - ā z) w(z)` satisfies the same boundary condition. -/
theorem fderivWithin_mobius_sub_mem (c : ℂ) (hc : c ≠ 0) (k : ℤ) (a : ℂ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1))
    (hbc : ∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) :
    ∀ t : ℝ, ∃ s : ℝ,
      fderivWithin ℝ w (closedBall 0 1) (ccwLoop 1 t) (a - conj a * ccwLoop 1 t ^ 2) -
        (k : ℂ) * (a * conj (ccwLoop 1 t) - conj a * ccwLoop 1 t) * w (ccwLoop 1 t) =
        s • (c * ccwLoop 1 t ^ k) := by
  sorry

end FiniteEnergyPlane
