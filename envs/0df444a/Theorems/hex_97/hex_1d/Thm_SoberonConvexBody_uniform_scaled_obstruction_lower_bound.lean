-- Prove2me | Theorems.hex_97.hex_1d.Thm_SoberonConvexBody_uniform_scaled_obstruction_lower_bound
-- name    : SoberonConvexBody.uniform_scaled_obstruction_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:50.863938+00:00
-- url     : https://prove2.me/theorems/971d53fd-237c-56ca-b329-ea3197249b6f
-- title:
--   Soberon Convex Body: uniform scaled obstruction lower bound
-- statement:
--   Compactness turns pointwise nonvanishing on the orthogonal group into a
--   uniform positive lower bound.  We state it directly on frames to avoid choosing
--   between matrix and column representations in the rest of the development.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L79-L121
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L79-L121

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.uniform_scaled_obstruction_lower_bound
    {tau : ℝ}
    (hnz : ∀ q : Fin 4 → E4,
      Tensors.IsONFrame q → Tensors.obstruction tau q ≠ 0) :
    ∃ m : ℝ, 0 < m ∧
      ∀ q : Fin 4 → E4, Tensors.IsONFrame q →
        m ≤ ‖scaledObstruction tau q‖ := by sorry
