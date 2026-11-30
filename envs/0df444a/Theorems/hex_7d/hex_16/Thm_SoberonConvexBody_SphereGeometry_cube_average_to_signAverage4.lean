-- Prove2me | Theorems.hex_7d.hex_16.Thm_SoberonConvexBody_SphereGeometry_cube_average_to_signAverage4
-- name    : SoberonConvexBody.SphereGeometry.cube_average_to_signAverage4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:06:20.419077+00:00
-- url     : https://prove2.me/theorems/7d16d7c4-42b2-4956-9bc6-730b9f180fa4
-- title:
--   Sphere Geometry: cube average to sign Average4
-- statement:
--   Convert the finite cube sum into the sixteen-term real sign average.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L216-L223
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean#L216-L223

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

theorem SoberonConvexBody.SphereGeometry.cube_average_to_signAverage4
    (F : Real -> Real -> Real -> Real -> Real) :
    (1 / 16 : Real) * (∑ s : SignQuad,
      F (signFactor s.1) (signFactor s.2.1)
        (signFactor s.2.2.1) (signFactor s.2.2.2)) =
      Tensors.signAverage4 F := by sorry
