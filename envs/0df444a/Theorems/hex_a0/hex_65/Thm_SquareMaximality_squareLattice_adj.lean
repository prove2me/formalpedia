-- Prove2me | Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
-- name    : SquareMaximality.squareLattice_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:43.361768+00:00
-- url     : https://prove2.me/theorems/a0654514-9206-5272-a00c-9d555bee4c2e
-- title:
--   Square Maximality: square Lattice adj
-- statement:
--   The Square Maximality construction uses the square Lattice adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L35-L37
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Graph.lean#L35-L37

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.squareLattice_adj (p q : Point) :
    squareLattice.Adj p q ↔ manhattanDist p q = 1 := by sorry
