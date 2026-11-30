-- Prove2me | Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
-- name    : O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:45.296816+00:00
-- url     : https://prove2.me/theorems/800f82d8-b065-5c01-a8b6-aa09ce72ea77
-- title:
--   Stage3 Anchor: first Order Convex of coordinate Gradient
-- statement:
--   Source first-order convexity, derived from convexity and the actual
--   coordinate representation of the Frechet derivative.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L43-L56
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L43-L56

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient {d : ℕ} {f : Vec d → ℝ}
    {grad : Vec d → Vec d} (hconv : IsConvexObjective f)
    (hgrad : IsCoordinateGradient f grad) : FirstOrderConvex f grad := by sorry
