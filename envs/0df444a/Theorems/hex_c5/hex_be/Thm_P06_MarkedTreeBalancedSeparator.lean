-- Prove2me | Theorems.hex_c5.hex_be.Thm_P06_MarkedTreeBalancedSeparator
-- name    : P06_MarkedTreeBalancedSeparator
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:04:09.276484+00:00
-- url     : https://prove2.me/theorems/c5be6152-dfa9-5284-bfa7-5d55e671de15
-- title:
--   A tree-decomposition bag balances any marked vertex set
-- statement:
--   For every finite simple graph, every finite tree decomposition D of that graph, and every subset A of its vertices, there is a bag S of D with |S| ≤ D.width + 1 and a partition of all vertices into pairwise disjoint sets L, S, R. No edge joins L to R, and 3|L ∩ A| ≤ 2|A| and 3|R ∩ A| ≤ 2|A|. The marked set may be empty or the whole vertex set.
-- source:
--   Marked-vertex version of the finite tree-decomposition separator argument. The proof assigns unit weight to each marked vertex and zero to all other vertices.

import Definitions.hex_a6.hex_d7.Def_P06_MarkedTreeSeparatorModel

theorem P06_MarkedTreeBalancedSeparator : MarkedTreeSeparator.Statement := by sorry
