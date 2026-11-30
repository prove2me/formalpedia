-- Prove2me | Theorems.hex_b7.hex_46.Thm_SoberonConvexBody_radial_rhs_positive_small
-- name    : SoberonConvexBody.radial_rhs_positive_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:56.675132+00:00
-- url     : https://prove2.me/theorems/b746f036-9dc4-5ebd-bccd-f261271864cd
-- title:
--   Soberon Convex Body: radial rhs positive small
-- statement:
--   For sufficiently small parameter, the fourth power of the radial function
--   is uniformly positive.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L296-L312
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L296-L312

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

theorem SoberonConvexBody.radial_rhs_positive_small (tau : ℝ) :
    ∃ eps0 : ℝ, 0 < eps0 ∧
      ∀ eps, |eps| < eps0 →
        ∀ u : E4, ‖u‖ = 1 → 0 < 1 + eps * angularPerturbation tau u := by sorry
