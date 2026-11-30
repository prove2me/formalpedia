-- Prove2me | Theorems.hex_54.hex_b4.Thm_SoberonConvexBody_continuous_angularPerturbation
-- name    : SoberonConvexBody.continuous_angularPerturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:33.366324+00:00
-- url     : https://prove2.me/theorems/54b483e1-1e61-578e-bb03-1bb262274b87
-- title:
--   Soberon Convex Body: continuous angular Perturbation
-- statement:
--   The angular polynomial is continuous.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L65-L68
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L65-L68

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

theorem SoberonConvexBody.continuous_angularPerturbation (tau : ℝ) :
    Continuous (angularPerturbation tau) := by sorry
