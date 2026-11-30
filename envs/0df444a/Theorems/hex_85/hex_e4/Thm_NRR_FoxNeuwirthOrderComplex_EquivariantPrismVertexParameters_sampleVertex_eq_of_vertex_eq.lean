-- Prove2me | Theorems.hex_85.hex_e4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_sampleVertex_eq_of_vertex_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.sampleVertex_eq_of_vertex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:32.463762+00:00
-- url     : https://prove2.me/theorems/85e4b8f1-4e69-5d16-a7c6-3ff053e2a8c1
-- title:
--   Equivariant Prism Vertex Parameters: sample Vertex eq of vertex eq
-- statement:
--   Local copies of one geometric prism vertex determine the same global sampled vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L201-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L201-L210

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.sampleVertex_eq_of_vertex_eq
    (hp : Nat.Prime p) (N L : Nat)
    {q q' : PrismCell hp N L} {i i' : Fin (p + 1)}
    (h : SubdivisionPrismCharts.vertex hp N L q i =
      SubdivisionPrismCharts.vertex hp N L q' i') :
    sampleVertex hp N L (q, i) = sampleVertex hp N L (q', i') := by sorry
