-- Prove2me | Theorems.hex_4b.hex_26.Thm_TCS500_Atlas_TCS6555
-- name    : TCS500.Atlas.TCS6555
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:45.876693+00:00
-- url     : https://prove2.me/theorems/4b267f4b-b28b-5d8a-8ffd-98df2d0236d4
-- title:
--   Optimal exact single-source shortest paths in CONGEST (TCS-6555)
-- statement:
--   For every fixed integer $b\ge 1$, do there exist constants $K,c>0$ and a uniform randomized CONGEST algorithm which, on every connected simple undirected graph with $n\ge 2$ vertices, integer edge weights in $[0,n^{b}]$ and a designated source s, makes every vertex output its exact weighted distance from s in at most $K(\sqrt{n}+D)(\log _{2}(n+2))^{c}$ rounds on every execution, with simultaneous correctness probability at least $1- n^{- 3}$? Here D is the diameter of the unweighted graph.
--
--   A path length is the sum of its edge weights; the distance is the minimum path length, and the source distance is zero. D is the maximum over vertex pairs of the minimum number of edges on a path between them. The graph itself is the [CONGEST network](https://vaclavrozhon.github.io/atlas/definitions.html#distributed-rounds). In each synchronous round, each endpoint of each edge can send at most $B\lceil \log _{2}(n+2)\rceil$ bits to the other endpoint, for a constant B depending only on b. Nodes initially know n,b, the source identifier, their own identifiers, and the identifiers and weights of incident neighbours. Identifiers are distinct integers in $[n^{2}]$. Local computation and memory are unrestricted, but each local computation between rounds terminates. Nodes use independent private fair random bits. One finite program, allowed to depend on b, runs at all nodes; no global graph description, advice, routing tables or preprocessing is supplied. The graph, weights, source and identifiers are fixed before randomness is drawn. Output at v is an ordinary binary integer for $\operatorname{dist}(s,v)$, stored locally. The guarantee concerns all vertices together, over all coins. All communication, including finding termination and any preprocessing, counts in the round bound. K,c,B are independent of n,D and the instance; no value of D is initially supplied.
--
--   Prove that for every fixed weight exponent b there is a single uniform algorithm meeting the stated $O((\sqrt{n}+D)\operatorname{polylog} n)$ round bound on every execution and the simultaneous $1- n^{- 3}$ correctness probability on every eligible network. Alternatively, prove that this is impossible for at least one fixed b, for every choice of algorithm and fixed constants K,c,B. An approximation guarantee, an $n^{o(1)}$ overhead not bounded by a fixed power of log n, or a result for only one diameter regime is not the stated affirmative answer.
-- source:
--   TCS-6555, Optimal exact single-source shortest paths in CONGEST, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6555. Andreas Padalkin; Christian Scheideler Polylogarithmic time algorithms for shortest path forests in programmable matter, Published 18 April 2026; §1.2 related work summarizes CONGEST bounds. Its own theorems concern the geometric amoebot model with reconfigurable circuits, not this card’s network model https://link.springer.com/article/10.1007/s00446-026-00505-2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean (AtlasA.TCS6555).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6555 :
    AtlasA.TCS6555 := by sorry
