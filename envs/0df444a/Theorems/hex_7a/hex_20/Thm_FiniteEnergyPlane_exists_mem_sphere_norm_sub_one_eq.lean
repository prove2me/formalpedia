-- Prove2me | Theorems.hex_7a.hex_20.Thm_FiniteEnergyPlane_exists_mem_sphere_norm_sub_one_eq
-- name    : FiniteEnergyPlane.exists_mem_sphere_norm_sub_one_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T00:11:30.682093+00:00
-- url     : https://prove2.me/theorems/7a203cc7-ae9a-5f7f-8006-ab19505e41c3
-- title:
--   Every distance in [0, 2] from 1 is attained on the unit circle
-- statement:
--   For every real $t$ with $0\le t\le 2$ there is a point $w$ of the unit circle, $|w|=1$, with
--   $$|w-1|=t .$$
--
--   Role: every distance from the boundary point $1$ that occurs in the closed unit disk is realized on the unit circle. It is used to attach to an interior point $z$ near $1$ a point of the boundary circle at the same distance from $1$.
--
--   **Formalization Note** The circle is `sphere (0 : ℂ) 1`; the distance is `‖w - 1‖`.
-- source:
--   Elementary

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FiniteEnergyPlane

open Metric

/-- Every distance `t ∈ [0, 2]` from the boundary point `1` is attained on the unit circle: there
is `w` with `|w| = 1` and `|w - 1| = t`. -/
theorem exists_mem_sphere_norm_sub_one_eq (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ w ∈ sphere (0 : ℂ) 1, ‖w - 1‖ = t := by
  sorry

end FiniteEnergyPlane
