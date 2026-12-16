-- Prove2me | Theorems.hex_57.hex_6d.Thm_P09ATheorem
-- name    : P09ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:51:56.830685+00:00
-- url     : https://prove2.me/theorems/576dd3ee-7913-53af-8a93-0ec81062ddcc
-- title:
--   Linear width lower bounds for coordinate-preserving existential encodings of vertex cover
-- statement:
--   Let G be a simple graph with maximum degree D, with the smaller shore of each cut having size at most K times the number of left vertices adjacent to the right shore. In any existential CNF representing the vertex-cover function on its original free coordinates, every primal or incidence tree decomposition of width w satisfies |V| ≤ (2 + 8K(D+1)^2)(w+1).
-- source:
--   P09, 20261206T121815Z.

import Definitions.hex_50.hex_0e.Def_P09AResult

theorem P09ATheorem : ProjectedWidth.Lower := by sorry
