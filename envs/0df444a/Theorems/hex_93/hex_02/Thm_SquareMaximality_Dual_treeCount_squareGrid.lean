-- Prove2me | Theorems.hex_93.hex_02.Thm_SquareMaximality_Dual_treeCount_squareGrid
-- name    : SquareMaximality.Dual.treeCount_squareGrid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:13.557952+00:00
-- url     : https://prove2.me/theorems/930296cf-776a-597b-bf4c-8da43b11d329
-- title:
--   Dual: tree Count square Grid
-- statement:
--   The finite-coordinate square grid has the manuscript's rectangular
--   spanning-tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L111-L115
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L111-L115

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.treeCount_squareGrid (n : ℕ) :
    treeCount (squareGrid n) = tauRect n n := by sorry
