-- Prove2me | Theorems.hex_ba.hex_5d.Thm_SoberonConvexBody_Ellipsoid_norm_add_sq
-- name    : SoberonConvexBody.Ellipsoid.norm_add_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:24.648508+00:00
-- url     : https://prove2.me/theorems/ba5d4dee-1b57-5382-8dbb-ad85d5c718f7
-- title:
--   Ellipsoid: norm add sq
-- statement:
--   The Ellipsoid construction uses the norm add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L38-L42
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L38-L42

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

theorem SoberonConvexBody.Ellipsoid.norm_add_sq (x y : E4) :
    norm (x+y)^2 = norm x^2 + 2*inner Real x y + norm y^2 := by sorry
