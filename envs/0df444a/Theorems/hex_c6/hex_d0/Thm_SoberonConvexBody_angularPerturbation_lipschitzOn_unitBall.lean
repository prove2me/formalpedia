-- Prove2me | Theorems.hex_c6.hex_d0.Thm_SoberonConvexBody_angularPerturbation_lipschitzOn_unitBall
-- name    : SoberonConvexBody.angularPerturbation_lipschitzOn_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:25.606056+00:00
-- url     : https://prove2.me/theorems/c6d0d0c4-5724-517d-82ab-2abc157ffbfb
-- title:
--   Soberon Convex Body: angular Perturbation lipschitz On unit Ball
-- statement:
--   On the closed unit ball the angular polynomial has a global Lipschitz
--   constant.  This follows from the compact convex `C¹` mean-value theorem in
--   mathlib.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L79-L87
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L79-L87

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

theorem SoberonConvexBody.angularPerturbation_lipschitzOn_unitBall (tau : ℝ) :
    ∃ L : NNReal,
      LipschitzOnWith L (angularPerturbation tau)
        (Metric.closedBall (0 : E4) 1) := by sorry
