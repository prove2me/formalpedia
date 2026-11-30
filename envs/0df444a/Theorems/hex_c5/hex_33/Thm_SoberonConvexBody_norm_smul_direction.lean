-- Prove2me | Theorems.hex_c5.hex_33.Thm_SoberonConvexBody_norm_smul_direction
-- name    : SoberonConvexBody.norm_smul_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:37.349132+00:00
-- url     : https://prove2.me/theorems/c533f2aa-87fd-40be-8456-078aa05d6024
-- title:
--   Soberon Convex Body: norm smul direction
-- statement:
--   Multiplying the direction by the norm recovers a nonzero vector.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L131-L134
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L131-L134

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

theorem SoberonConvexBody.norm_smul_direction {x : E4} (hx : x ≠ 0) :
    ‖x‖ • direction x = x := by sorry
