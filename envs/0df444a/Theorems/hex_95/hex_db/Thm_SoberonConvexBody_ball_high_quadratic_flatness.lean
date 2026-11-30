-- Prove2me | Theorems.hex_95.hex_db.Thm_SoberonConvexBody_ball_high_quadratic_flatness
-- name    : SoberonConvexBody.ball_high_quadratic_flatness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:30.191152+00:00
-- url     : https://prove2.me/theorems/95db0681-ab47-4bbc-bf65-663eab49e3a4
-- title:
--   Soberon Convex Body: ball high quadratic flatness
-- statement:
--   Uniform quadratic flatness of high Walsh coefficients for the unit ball.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L48-L57
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L48-L57

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.ball_high_quadratic_flatness :
    ∃ delta C : ℝ, 0 < delta ∧ 0 < C ∧
      ∀ d c q,
        0 ≤ d → d < delta →
        UnitCfg c → Tensors.IsONFrame q →
        (∀ i, |c.offset i| ≤ d) →
        (∀ i, ‖c.normal i - q i‖ ≤ d) →
        ‖highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c‖
          ≤ C * d ^ 2 := by sorry
