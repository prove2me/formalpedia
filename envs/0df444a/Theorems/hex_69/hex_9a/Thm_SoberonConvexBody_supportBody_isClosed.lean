-- Prove2me | Theorems.hex_69.hex_9a.Thm_SoberonConvexBody_supportBody_isClosed
-- name    : SoberonConvexBody.supportBody_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:58.779132+00:00
-- url     : https://prove2.me/theorems/699a994c-b009-56d6-a15a-29a4e5f28931
-- title:
--   Soberon Convex Body: support Body is Closed
-- statement:
--   The Wulff body is closed, being an intersection of closed halfspaces.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L152-L165
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L152-L165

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

theorem SoberonConvexBody.supportBody_isClosed (tau eps : ℝ) : IsClosed (supportBody tau eps) := by sorry
