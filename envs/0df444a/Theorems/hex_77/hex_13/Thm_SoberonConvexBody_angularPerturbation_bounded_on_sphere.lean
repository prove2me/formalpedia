-- Prove2me | Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere
-- name    : SoberonConvexBody.angularPerturbation_bounded_on_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:43.006042+00:00
-- url     : https://prove2.me/theorems/771314c9-d5c3-5660-a19b-84557668da5d
-- title:
--   Soberon Convex Body: angular Perturbation bounded on sphere
-- statement:
--   A continuous angular polynomial is uniformly bounded on the unit sphere.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L90-L107
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L90-L107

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

theorem SoberonConvexBody.angularPerturbation_bounded_on_sphere (tau : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M := by sorry
