-- Prove2me | Theorems.hex_4d.hex_b5.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_value_pos_of_vertex_pos
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.value_pos_of_vertex_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:06.895937+00:00
-- url     : https://prove2.me/theorems/4db55402-969a-5ea8-8983-264fbdf50ac6
-- title:
--   Coordinate Affine Vertex Map: value pos of vertex pos
-- statement:
--   If every coordinate at every vertex is positive, every affine coordinate is positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L159-L173
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L159-L173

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.value_pos_of_vertex_pos
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (hpos : ∀ c i, 0 < F.vertexValue c i)
    (i : Fin p) :
    0 < F.value s w i := by sorry
