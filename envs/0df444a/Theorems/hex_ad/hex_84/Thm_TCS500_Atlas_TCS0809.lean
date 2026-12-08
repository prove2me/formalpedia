-- Prove2me | Theorems.hex_ad.hex_84.Thm_TCS500_Atlas_TCS0809
-- name    : TCS500.Atlas.TCS0809
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:55.618604+00:00
-- url     : https://prove2.me/theorems/ad840fc1-4e2d-5be6-8581-9ced75a636fc
-- title:
--   Strongly polynomial planar minimum-cost flow (TCS-0809)
-- statement:
--   Is there a uniform deterministic strongly polynomial algorithm for minimum-cost flow in a planar directed graph whose worst-case number of arithmetic operations and comparisons is $o(n^{2}\log(n+2))$, where $n$ is the number of vertices? The algorithm must return an exact minimum-cost feasible flow, or correctly report infeasibility, for all rational capacities, costs and vertex supplies.
--
--   The input is a finite directed graph with vertex set $[n]$, no loops and at most one arc for each ordered pair of vertices; opposite arcs are allowed. The underlying undirected graph is planar, and a combinatorial planar embedding is supplied. Thus the number of arcs is $O(n)$. Each arc $a$ has a finite rational capacity $u_a\geq0$ and rational cost $c_a$, and each vertex $v$ has rational supply $b_v$, with $\sum_v b_v=0$. All numerators and positive denominators are encoded in binary; no magnitude bound is imposed. A feasible flow assigns rational $f_a$ with $0\leq f_a\leq u_a$ and $\sum_{a\text{ out of }v} f_a-\sum_{a\text{ into }v}f_a=b_v$ at each vertex. Its cost is $\sum_a c_a f_a$. Strong polynomiality means a bound polynomial in $n$ on exact rational arithmetic operations, comparisons and index/memory operations, independent of all numeric bit lengths, together with a polynomial bound in total input bit length on every intermediate number’s encoding length. Arithmetic uses addition, subtraction, multiplication and division by nonzero values. The algorithm has finite uniform code and no advice, randomness or oracle. The little-o improvement means that there is a function $T(n)$ bounding its operation count on every such $n$-vertex input with $T(n)/(n^{2}\log(n+2))\to0$. The source’s instruction to beat the stated bound is interpreted as an asymptotic little-o improvement, not merely a smaller leading constant. The simple planar-network convention prevents arbitrarily many parallel arcs from hiding an unbounded input size in $n$.
--
--   Supply a complete Lean-checked proof of existence of an algorithm with the exact flow guarantee, little-o operation bound and polynomial intermediate bit lengths, or prove that no such deterministic strongly polynomial algorithm exists. A speedup for bounded numerical data, an approximation algorithm, or a lower leading constant at the same asymptotic order does not answer the stated question.
-- source:
--   TCS-0809, Strongly polynomial planar minimum-cost flow, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0809. Jeff Erickson (problem proposer) Algorithms for Optimization Problems in Planar Graphs: Mincost flow in planar graphs, Seminar 13421 report, Section 4.13, printed p. 56 (page 21 of the individual report); source model and strongly polynomial target. https://doi.org/10.4230/DagRep.3.10.36. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Arithmetic.lean (AtlasA.Arith.TCS0809).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS0809 :
    AtlasA.Arith.TCS0809 := by sorry
