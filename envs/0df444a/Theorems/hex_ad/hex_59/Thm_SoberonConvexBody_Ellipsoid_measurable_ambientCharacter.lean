-- Prove2me | Theorems.hex_ad.hex_59.Thm_SoberonConvexBody_Ellipsoid_measurable_ambientCharacter
-- name    : SoberonConvexBody.Ellipsoid.measurable_ambientCharacter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:53.590278+00:00
-- url     : https://prove2.me/theorems/ad593b77-daff-5d95-bd75-9be4d7fa2d7f
-- title:
--   Ellipsoid: measurable ambient Character
-- statement:
--   The Ellipsoid construction uses the measurable ambient Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L19-L26
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L19-L26

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.measurable_ambientCharacter (I : Walsh4.Index) : Measurable (ambientCharacter I) := by sorry
