-- Prove2me | Theorems.hex_ac.hex_2c.Thm_P06_FixedOrderClauseTreeSelectorDegree
-- name    : P06_FixedOrderClauseTreeSelectorDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:17:17.931358+00:00
-- url     : https://prove2.me/theorems/ac2cb719-234c-5400-be20-f851d09e6414
-- title:
--   Exact degree and a highest-degree monomial for fixed-order clause-tree selectors
-- statement:
--   For every topologically indexed forest on n clause vertices and every fixed permutation of those vertices, query each vertex v by directing its incident edges away from it. A vertex is covered when an edge points to it. Consider the GF(2) multilinear selector for v being the first uncovered vertex in the fixed order. The four-state query returns none exactly for the zero polynomial. Otherwise it returns its exact highest degree k and a set of k coordinates whose monomial has coefficient one. The charged run returns the identical answer with at most 85n work units. Running all queries in index order returns the corresponding list with total charge at most 85n². These are bounds for the specified unit-cost schedule, not bit complexity for arbitrary-precision arithmetic, internal costs of rank or adjacency oracles, or allocator behavior. The theorem does not optimize the order or solve general P06.
-- source:
--   P06 fixed-order clause-tree selector subproblem: coefficient parity, dynamic programming and witness reconstruction on topological forests.

import Definitions.hex_d3.hex_9a.Def_P06_ClauseTreeSelector

theorem P06_FixedOrderClauseTreeSelectorDegree : P06ClauseTreeDP.Trace.FixedOrderSelectorStatement := by sorry
