-- Prove2me | Theorems.hex_5a.hex_62.Thm_SoberonConvexBody_highWalsh_centered_onFrame
-- name    : SoberonConvexBody.highWalsh_centered_onFrame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:06.664926+00:00
-- url     : https://prove2.me/theorems/5a62c571-e704-5692-95d8-73f5350fb479
-- title:
--   Soberon Convex Body: high Walsh centered on Frame
-- statement:
--   Exact computation at a centered orthonormal frame, using the five
--   positive coordinate moments rather than assumed numerical sphere constants.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L669-L690
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L669-L690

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

theorem SoberonConvexBody.highWalsh_centered_onFrame
    (tau eps : Real) (q : Fin 4 -> E4)
    (hq : Tensors.IsONFrame q)
    (hpos : forall u : E4, norm u = 1 ->
      0 <= 1 + eps * angularPerturbation tau u) :
    highWalsh (radialMeasure tau eps)
      ⟨ q, fun _ => 0 ⟩ = eps • scaledObstruction tau q := by sorry
