-- Prove2me | Theorems.hex_b6.hex_70.Thm_SoberonConvexBody_SphereGeometry_integral_centered_character
-- name    : SoberonConvexBody.SphereGeometry.integral_centered_character
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:12:31.060518+00:00
-- url     : https://prove2.me/theorems/b67039d6-54f0-5ded-bb00-426dc8718545
-- title:
--   Sphere Geometry: integral centered character
-- statement:
--   The sphere integral of a nonempty centered character vanishes.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L71-L77
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L71-L77

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry

theorem SoberonConvexBody.SphereGeometry.integral_centered_character (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (I : Walsh4.Index) (hI : I.Nonempty) :
    (∫ u : UnitSphere, Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V)
      ∂ sphereVolume) = 0 := by sorry
