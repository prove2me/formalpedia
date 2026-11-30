-- Prove2me | Theorems.hex_d1.hex_b4.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_realizationPoint_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.realizationPoint_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:47.221827+00:00
-- url     : https://prove2.me/theorems/d1b4784d-307e-53a9-95ea-d5fb06ec514d
-- title:
--   Simplex: realization Point vertex
-- statement:
--   A chart sends a standard vertex to the corresponding realization vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L100-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L100-L127

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.realizationPoint_vertex
    (s : Simplex p d) (i : Fin (d + 1)) :
    s.realizationPoint (StandardSimplex.ofDelta (stdSimplex.vertex (S := Real) i)) =
      Realization.vertex (s i) := by sorry
