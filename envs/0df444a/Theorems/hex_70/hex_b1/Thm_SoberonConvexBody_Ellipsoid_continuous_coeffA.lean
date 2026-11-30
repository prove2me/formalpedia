-- Prove2me | Theorems.hex_70.hex_b1.Thm_SoberonConvexBody_Ellipsoid_continuous_coeffA
-- name    : SoberonConvexBody.Ellipsoid.continuous_coeffA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:30.029536+00:00
-- url     : https://prove2.me/theorems/70b15f41-1a62-5f45-a0db-06a2ff3c5a0f
-- title:
--   Ellipsoid: continuous coeff A
-- statement:
--   The Ellipsoid construction uses the continuous coeff A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L55-L56
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L55-L56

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

theorem SoberonConvexBody.Ellipsoid.continuous_coeffA (e : E4 ≃ₗ[Real] E4) : Continuous (coeffA e) := by sorry
