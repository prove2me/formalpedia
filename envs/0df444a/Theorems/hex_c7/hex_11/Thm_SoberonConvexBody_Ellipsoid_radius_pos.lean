-- Prove2me | Theorems.hex_c7.hex_11.Thm_SoberonConvexBody_Ellipsoid_radius_pos
-- name    : SoberonConvexBody.Ellipsoid.radius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:37.12935+00:00
-- url     : https://prove2.me/theorems/c7116a7a-fdeb-566f-8c5a-822eb14f17ea
-- title:
--   Ellipsoid: radius pos
-- statement:
--   The Ellipsoid construction uses the radius pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L66-L68
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L66-L68

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.radius_pos (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (u : UnitSphere) : 0 < radius e t u := by sorry
