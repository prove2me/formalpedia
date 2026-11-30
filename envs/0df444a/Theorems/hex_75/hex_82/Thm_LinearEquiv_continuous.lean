-- Prove2me | Theorems.hex_75.hex_82.Thm_LinearEquiv_continuous
-- name    : LinearEquiv.continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:11:30.098621+00:00
-- url     : https://prove2.me/theorems/7582bf53-3f37-5d0d-8cd0-5e7e63d26292
-- title:
--   Linear Equiv: continuous
-- statement:
--   The Linear Equiv construction uses the continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L22-L23
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidExpansion.lean#L22-L23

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

theorem LinearEquiv.continuous (e : E4 ≃ₗ[Real] E4) : Continuous e := by sorry
