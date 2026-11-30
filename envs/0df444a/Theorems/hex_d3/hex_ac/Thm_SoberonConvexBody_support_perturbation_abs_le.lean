-- Prove2me | Theorems.hex_d3.hex_ac.Thm_SoberonConvexBody_support_perturbation_abs_le
-- name    : SoberonConvexBody.support_perturbation_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:53.867298+00:00
-- url     : https://prove2.me/theorems/d3ac4655-a784-4abf-9f07-856d20ab4111
-- title:
--   Soberon Convex Body: support perturbation abs le
-- statement:
--   Uniform control of the support perturbation from a uniform bound on `f`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L196-L203
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L196-L203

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

theorem SoberonConvexBody.support_perturbation_abs_le
    {tau eps M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    {u : E4} (hu : ‖u‖ = 1) :
    |(eps / 4) * angularPerturbation tau u| ≤ |eps| * M / 4 := by sorry
