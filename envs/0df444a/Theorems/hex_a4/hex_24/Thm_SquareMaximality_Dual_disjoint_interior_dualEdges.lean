-- Prove2me | Theorems.hex_a4.hex_24.Thm_SquareMaximality_Dual_disjoint_interior_dualEdges
-- name    : SquareMaximality.Dual.disjoint_interior_dualEdges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:23.50815+00:00
-- url     : https://prove2.me/theorems/a424f5fc-f1c7-521b-ba7f-b9dd8f862e23
-- title:
--   Dual: disjoint interior dual Edges
-- statement:
--   Distinct interior components generate disjoint dual edge-label blocks.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L142-L148
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L142-L148

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.disjoint_interior_dualEdges
    (R S : ℕ) (A : Finset Point)
    {i j : Fin (Boundary.canonicalInteriorCount R S A)} (hij : i ≠ j) :
    Disjoint (vacancyDualEdges (canonicalInteriorPrimal R S A i))
      (vacancyDualEdges (canonicalInteriorPrimal R S A j)) := by sorry
