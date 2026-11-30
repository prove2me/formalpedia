-- Prove2me | Theorems.hex_bc.hex_3c.Thm_SoberonConvexBody_Ellipsoid_measurableSet_region
-- name    : SoberonConvexBody.Ellipsoid.measurableSet_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:57.346495+00:00
-- url     : https://prove2.me/theorems/bc3c2be5-22fb-5957-97a5-98cc70063cca
-- title:
--   Ellipsoid: measurable Set region
-- statement:
--   The Ellipsoid construction uses the measurable Set region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L38-L42
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L38-L42

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.measurableSet_region (e : E4 ≃ₗ[Real] E4) (t : E4) :
    MeasurableSet (region e t) := by sorry
