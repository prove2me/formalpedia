-- Prove2me | Theorems.hex_a7.hex_d4.Thm_TCS500_Atlas_TCS6504
-- name    : TCS500.Atlas.TCS6504
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:12.838557+00:00
-- url     : https://prove2.me/theorems/a7d40542-716f-51ca-9d17-8b3113727fbc
-- title:
--   Perfect matching in NC (TCS-6504)
-- statement:
--   Do there exist constants $C,a,b>0$ and a logspace-uniform family of Boolean circuits which, on the adjacency matrix of every n-vertex simple undirected graph, output a perfect matching or correctly report that none exists, with at most $C(n+2)^{a}$ gates and depth at most $C(\log _{2}(n+2))^{b}$?
--
--   The input is the $n\times n$ binary adjacency matrix of a graph on $[n]$, with symmetry and zero diagonal promised. A perfect matching is a set of edges with exactly one edge incident to each vertex. Output is a flag and an $n\times n$ binary incidence matrix for the chosen matching; when the flag reports nonexistence the remaining output bits are ignored. The empty graph has the empty perfect matching. Circuits use fan-in-two $\mathrm{AND}/\mathrm{OR}$, fan-in-one NOT, constants 0,1 and unrestricted fan-out. Depth counts gates on the longest input-output path and size counts gates; the $n^{2}$ output positions are specified as part of the description. A deterministic Turing transducer on unary input $1^{n}$ writes the description using $O(\log _{2}(n+2))$ work bits, with read-only input and write-only output. Constants and generator are fixed across n; every valid input must receive an exact answer. No randomness, oracle, advice, bipartiteness or other structural graph promise is supplied.
--
--   Prove the existence of the stated logspace-uniform polynomial-size, polylogarithmic-depth search circuits on all simple undirected graphs, or prove that no such family exists. A negative answer rules out every fixed choice of the size and depth exponents and constants. An algorithm only for bipartite graphs, or one using quasipolynomial circuit size or catalytic auxiliary memory, does not meet the specified positive criterion.
-- source:
--   TCS-6504, Perfect matching in NC, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6504. Ola Svensson and Jakub Tarnawski The Matching Problem in General Graphs Is in Quasi-NC, FOCS 2017; main theorem and matching-polytope framework https://doi.org/10.1109/FOCS.2017.70. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Uniform.lean (AtlasA.TCS6504).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6504 :
    AtlasA.TCS6504 := by sorry
