-- Prove2me | Theorems.hex_53.hex_42.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_vectorValue_homotopyAssignment
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.vectorValue_homotopyAssignment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:32.961721+00:00
-- url     : https://prove2.me/theorems/534239c2-7c6b-5483-82c1-461d0074c8fc
-- title:
--   Equivariant Prism Vertex Parameters: vector Value homotopy Assignment
-- statement:
--   Reconstructing the homotopy assignment gives the original homotopy value at every sampled
--   global vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L332-L339
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismVertexParameters.lean#L332-L339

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.vectorValue_homotopyAssignment
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (x : GlobalVertex hp N L) :
    vectorValue hp N L (homotopyAssignment hp N L H) x =
      H.map (CylinderPoint.toProd (globalPoint hp N L x)) := by sorry
