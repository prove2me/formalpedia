-- Prove2me | Theorems.hex_b7.hex_9f.Thm_NRR_AAK_simplestRoute_topFlagSubdivision_defined
-- name    : NRR.AAK.simplestRoute_topFlagSubdivision_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:43:09.874768+00:00
-- url     : https://prove2.me/theorems/b79f83a9-2cfe-5b1c-966b-525e355e2a09
-- title:
--   AAK: simplest Route top Flag Subdivision defined
-- statement:
--   Step S3 now has a concrete maximal-flag chain on the glued order complex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L194-L196
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L194-L196

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.AAK

theorem NRR.AAK.simplestRoute_topFlagSubdivision_defined :
    Nonempty (FoxNeuwirthOrderComplex.SimplicialChain (ZMod 2) 2 1) := by sorry
