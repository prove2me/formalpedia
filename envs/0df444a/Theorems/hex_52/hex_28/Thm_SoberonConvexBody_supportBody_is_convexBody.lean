-- Prove2me | Theorems.hex_52.hex_28.Thm_SoberonConvexBody_supportBody_is_convexBody
-- name    : SoberonConvexBody.supportBody_is_convexBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:48.791647+00:00
-- url     : https://prove2.me/theorems/52280dc1-2c49-462e-845b-9765c033f570
-- title:
--   Soberon Convex Body: support Body is convex Body
-- statement:
--   For small `eps`, the Wulff body is an honest convex body with nonempty
--   interior.  No differential geometry is used here.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L241-L292
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L241-L292

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.supportBody_is_convexBody (tau : ℝ) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      ∀ eps, |eps| < eps0 →
        ∃ K : ConvexBody E4,
          (K : Set E4) = supportBody tau eps ∧
          (interior (K : Set E4)).Nonempty := by sorry
