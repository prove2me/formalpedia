-- Prove2me | Theorems.hex_d2.hex_04.Thm_P2M_NRR_ConvexSubbody_eq_of_subset_of_area_eq__f4e36e5ffcf2
-- name    : P2M_NRR_ConvexSubbody_eq_of_subset_of_area_eq__f4e36e5ffcf2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:31:21.47969+00:00
-- url     : https://prove2.me/theorems/d2046d06-4299-5533-8540-c8a187f02ad6
-- title:
--   P2 M NRR Convex Subbody eq of subset of area eq  f4e36e5ffcf2: P2 M NRR Convex Subbody eq of subset of area eq  f4e36e5ffcf2
-- statement:
--   Ergonomic form of `eq_of_subset_of_area_eq` phrased with the subbody-to-set coercion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L94-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaRigidity.lean#L94-L100

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem P2M_NRR_ConvexSubbody_eq_of_subset_of_area_eq__f4e36e5ffcf2
    {C D : ConvexSubbody K}
    (hCD : (C : Set Plane) ⊆ D)
    (harea : C.area = D.area)
    (hDpos : 0 < D.area) :
    C = D := by sorry

alias «NRR».«ConvexSubbody».«eq_of_subset_of_area_eq'» := P2M_NRR_ConvexSubbody_eq_of_subset_of_area_eq__f4e36e5ffcf2
