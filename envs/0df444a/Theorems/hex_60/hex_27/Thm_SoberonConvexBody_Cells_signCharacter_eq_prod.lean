-- Prove2me | Theorems.hex_60.hex_27.Thm_SoberonConvexBody_Cells_signCharacter_eq_prod
-- name    : SoberonConvexBody.Cells.signCharacter_eq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:30.64274+00:00
-- url     : https://prove2.me/theorems/60272186-a312-503f-8f5e-519ee168ae0f
-- title:
--   Cells: sign Character eq prod
-- statement:
--   Product formula with the project's original boundary convention.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L21-L32
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L21-L32

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells

theorem SoberonConvexBody.Cells.signCharacter_eq_prod (c : HyperplaneCfg) (I : Walsh4.Index) (x : E4) :
    signCharacter c I x =
      ∏ i ∈ I, if c.offset i <= inner Real x (c.normal i)
        then (1 : Real) else -1 := by sorry
