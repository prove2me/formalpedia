-- Prove2me | Theorems.hex_4d.hex_40.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_vectorValue_smul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.vectorValue_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:24.178368+00:00
-- url     : https://prove2.me/theorems/4d408308-cb24-5831-81fc-83fa0a3425ba
-- title:
--   Equivariant Prism Vertex Parameters: vector Value smul
-- statement:
--   Every parameter assignment reconstructs a prime-equivariant vector assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L257-L275
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L257-L275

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.vectorValue_smul
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (g : PrimeSymmetry hp)
    (x : GlobalVertex hp N L) :
    vectorValue hp N L a (g • x) = g • vectorValue hp N L a x := by sorry
