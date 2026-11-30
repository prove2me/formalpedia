-- Prove2me | Theorems.hex_62.hex_74.Thm_SoberonConvexBody_angularPerturbation_lipschitz_on_sphere
-- name    : SoberonConvexBody.angularPerturbation_lipschitz_on_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:11.540331+00:00
-- url     : https://prove2.me/theorems/6274f99c-4331-5e52-92c9-9c886f7a8d51
-- title:
--   Soberon Convex Body: angular Perturbation lipschitz on sphere
-- statement:
--   Concrete real Lipschitz constant on the sphere, extracted from the compact
--   `C¹` theorem used in `Geometry.lean`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L185-L199
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffComparison.lean#L185-L199

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.angularPerturbation_lipschitz_on_sphere (tau : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
        |angularPerturbation tau v - angularPerturbation tau u| ≤
          L * ‖v - u‖ := by sorry
