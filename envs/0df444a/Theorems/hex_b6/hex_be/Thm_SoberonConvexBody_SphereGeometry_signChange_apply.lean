-- Prove2me | Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
-- name    : SoberonConvexBody.SphereGeometry.signChange_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:06:28.941947+00:00
-- url     : https://prove2.me/theorems/b6bead48-7062-4a47-b13a-8e097f8f888c
-- title:
--   Sphere Geometry: sign Change apply
-- statement:
--   The Sphere Geometry construction uses the sign Change apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L132-L133
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L132-L133

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.SphereGeometry.signChange_apply (s : SignQuad) (x : V) (i : Fin 4) :
    signChange s x i = signFactor (quadPattern s i) * x i := by sorry

attribute [defeq] SoberonConvexBody.SphereGeometry.signChange_apply
