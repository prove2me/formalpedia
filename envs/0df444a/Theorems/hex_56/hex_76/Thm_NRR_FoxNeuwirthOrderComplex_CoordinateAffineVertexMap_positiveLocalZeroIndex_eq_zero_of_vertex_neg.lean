-- Prove2me | Theorems.hex_56.hex_76.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_zero_of_vertex_neg
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_zero_of_vertex_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:54.241143+00:00
-- url     : https://prove2.me/theorems/5676fe81-5b99-5e4d-a8e8-b01537e30bfc
-- title:
--   Coordinate Affine Vertex Map: positive Local Zero Index eq zero of vertex neg
-- statement:
--   Negative endpoint local indices vanish.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L212-L219
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L212-L219

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_zero_of_vertex_neg
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hneg : ∀ c i, F.vertexValue c i < 0)
    (s : Simplex p (p - 1)) :
    F.positiveLocalZeroIndex hp s = 0 := by sorry
