-- Prove2me | Theorems.hex_7d.hex_a6.Thm_SoberonConvexBody_Ellipsoid_integral_region_character
-- name    : SoberonConvexBody.Ellipsoid.integral_region_character
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:50.069318+00:00
-- url     : https://prove2.me/theorems/7da60de1-65c6-5e60-b9e0-8e1ff162f848
-- title:
--   Ellipsoid: integral region character
-- statement:
--   The Ellipsoid construction uses the integral region character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L44-L53
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L44-L53

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.integral_region_character (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (I : Walsh4.Index) :
    (∫ x in region e t, ambientCharacter I x) =
      (1/4 : Real) * ∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4
        ∂sphereVolume := by sorry
