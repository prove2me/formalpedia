-- Prove2me | Theorems.hex_b0.hex_1a.Thm_Nemytskii_contDiffOn_one_of_norm_sub_sub_le_sq
-- name    : Nemytskii.contDiffOn_one_of_norm_sub_sub_le_sq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T11:11:23.504964+00:00
-- url     : https://prove2.me/theorems/b01a3d48-7ff5-5c83-bcc2-6fe60b01590b
-- title:
--   C¹ from a locally uniform quadratic remainder
-- statement:
--   Let $X, Z$ be real normed spaces, $U \subseteq X$ open, $T : X \to Z$ and $D : X \to \mathcal L(X, Z)$. Suppose that every $x_0 \in U$ has a radius $\delta > 0$ and a constant $M$ such that
--   $$\|T(x+v) - T(x) - D(x)v\| \le M\,\|v\|^2 \qquad\text{whenever } x,\ x+v \in B(x_0,\delta).$$
--   Then $T$ is $C^1$ on $U$.
--
--   **Role.** A criterion for continuous differentiability of maps into function spaces (e.g. superposition operators into $L^p$), where a candidate derivative and a quadratic remainder estimate are available but continuity of the derivative is not checked separately.
--
--   **Formalization Note.** $C^1$ is `ContDiffOn ℝ 1 T U`; $D$ is any function `X → X →L[ℝ] Z`.
-- source:
--   Standard calculus in normed spaces (mean value inequality, Taylor's formula)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Continuous differentiability from a locally uniform quadratic remainder.** Let `T : X → Z`
be a map between real normed spaces, `U ⊆ X` open, and `D : X → (X →L[ℝ] Z)`. Suppose every
`x₀ ∈ U` has a ball `B(x₀, δ)` and a constant `M` such that
`‖T (x + v) - T x - D x v‖ ≤ M ‖v‖²` whenever `x` and `x + v` lie in `B(x₀, δ)`.
Then `T` is `C¹` on `U`. -/
theorem contDiffOn_one_of_norm_sub_sub_le_sq {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} (hU : IsOpen U)
    (T : X → Z) (D : X → X →L[ℝ] Z)
    (h : ∀ x₀ ∈ U, ∃ δ > 0, ∃ M : ℝ, ∀ x ∈ ball x₀ δ, ∀ v : X, x + v ∈ ball x₀ δ →
      ‖T (x + v) - T x - D x v‖ ≤ M * ‖v‖ ^ 2) :
    ContDiffOn ℝ 1 T U := by
  sorry

end Nemytskii
