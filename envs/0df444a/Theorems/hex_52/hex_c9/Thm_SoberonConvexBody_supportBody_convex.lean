-- Prove2me | Theorems.hex_52.hex_c9.Thm_SoberonConvexBody_supportBody_convex
-- name    : SoberonConvexBody.supportBody_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:55.581146+00:00
-- url     : https://prove2.me/theorems/52c92e35-9f8a-5a5c-9196-c9bf45a86e08
-- title:
--   Soberon Convex Body: support Body convex
-- statement:
--   Convexity of the Wulff construction is immediate from halfspaces.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L137-L149
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L137-L149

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

theorem SoberonConvexBody.supportBody_convex (tau eps : ℝ) : Convex ℝ (supportBody tau eps) := by sorry
