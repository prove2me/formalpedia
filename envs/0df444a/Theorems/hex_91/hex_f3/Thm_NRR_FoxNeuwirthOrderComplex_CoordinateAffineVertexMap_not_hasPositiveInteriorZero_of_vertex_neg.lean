-- Prove2me | Theorems.hex_91.hex_f3.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_not_hasPositiveInteriorZero_of_vertex_neg
-- name    : NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.not_hasPositiveInteriorZero_of_vertex_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:11.11279+00:00
-- url     : https://prove2.me/theorems/91f38948-4aef-5b32-98b2-1efd7cc910bd
-- title:
--   Coordinate Affine Vertex Map: not has Positive Interior Zero of vertex neg
-- statement:
--   A coordinatewise-negative affine map has no positive zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L176-L190
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L176-L190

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

theorem NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.not_hasPositiveInteriorZero_of_vertex_neg
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hneg : ∀ c i, F.vertexValue c i < 0)
    (s : Simplex p (p - 1)) :
    ¬ F.HasPositiveInteriorZero hp s := by sorry
