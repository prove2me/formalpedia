-- Prove2me | Theorems.hex_5f.hex_58.Thm_SquareMaximality_Dual_disjoint_boundary_interior_dualEdges
-- name    : SquareMaximality.Dual.disjoint_boundary_interior_dualEdges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:08.334158+00:00
-- url     : https://prove2.me/theorems/5f58689d-384a-543a-99a8-fbba012663eb
-- title:
--   Dual: disjoint boundary interior dual Edges
-- statement:
--   The boundary dual edge block is disjoint from each interior block.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L133-L139
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L133-L139

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.disjoint_boundary_interior_dualEdges
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    Disjoint (vacancyDualEdges (canonicalBoundaryPrimal R S A))
      (vacancyDualEdges (canonicalInteriorPrimal R S A i)) := by sorry
