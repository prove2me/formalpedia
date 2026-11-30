-- Prove2me | Theorems.hex_6c.hex_21.Thm_SoberonConvexBody_Ellipsoid_radial_mem_iff
-- name    : SoberonConvexBody.Ellipsoid.radial_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:29.78+00:00
-- url     : https://prove2.me/theorems/6c215f15-97e8-58c3-9a63-b2d66996436a
-- title:
--   Ellipsoid: radial mem iff
-- statement:
--   The Ellipsoid construction uses the radial mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L79-L91
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L79-L91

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

theorem SoberonConvexBody.Ellipsoid.radial_mem_iff (e : E4 ≃ₗ[Real] E4) (t : E4)
    (ht : coeffC e t < 1) (u : UnitSphere) (r : Set.Ioi (0 : Real)) :
    (r : Real) • (u : E4) ∈ region e t ↔ (r : Real)^4 ≤ radius e t u ^ 4 := by sorry
