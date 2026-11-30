-- Prove2me | Theorems.hex_97.hex_42.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_globalValue_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.globalValue_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:09.138595+00:00
-- url     : https://prove2.me/theorems/9742db93-537d-5a52-bc90-0211619ce30a
-- title:
--   Coordinate Affine Vertex Map: global Value vertex
-- statement:
--   The global affine map agrees with the vertex data on realization vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L71-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L71-L76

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.globalValue_vertex
    (F : CoordinateAffineVertexMap p)
    (c : BarredPermutation p) :
    F.globalValue (Realization.vertex c) = F.vertexValue c := by sorry
