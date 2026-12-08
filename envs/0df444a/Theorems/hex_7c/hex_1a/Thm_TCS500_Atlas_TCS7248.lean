-- Prove2me | Theorems.hex_7c.hex_1a.Thm_TCS500_Atlas_TCS7248
-- name    : TCS500.Atlas.TCS7248
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:58.976159+00:00
-- url     : https://prove2.me/theorems/7c1ab40b-af76-58aa-a2ce-ef8a1545eba5
-- title:
--   Tutte’s 5-flow conjecture (TCS-7248)
-- statement:
--   Does every finite loopless bridgeless undirected multigraph $G=(V,E)$ admit an orientation $D$ of all its edges and a function $f:E\to\{1,2,3,4\}$ such that, at every vertex $v\in V$,
--
--   $$
--   \sum_{e\in E:\,\operatorname{head}_D(e)=v}f(e)=\sum_{e\in E:\,\operatorname{tail}_D(e)=v}f(e)
--   $$
--
--    as an equality of integers?
--
--   A finite loopless undirected multigraph has a finite vertex set $V$ and a finite set $E$ of distinct edge identities, each assigned an unordered pair of two distinct vertices. Multiple edges with the same pair of endpoints are allowed and counted separately in every sum. Two vertices lie in the same connected component when a finite sequence of incident edges joins them; a vertex is joined to itself by the empty sequence. A bridge is an edge whose deletion, with the vertex set retained, increases the number of connected components. Bridgeless means that no edge has this property. Disconnected graphs, isolated vertices and the graph with no vertices are allowed. An orientation chooses, for each edge, one endpoint as its tail and the other as its head. The orientation and all values are chosen together for the whole graph; conservation must hold at all vertices simultaneously. Empty sums equal zero. For an integer $k\ge2$, a nowhere-zero $k$-flow in this convention has the same conservation law and values in $\{1,\ldots,k-1\}$. Thus a 5-flow uses four possible positive integer values; it may use any subset of them. Equivalently, after fixing an arbitrary reference orientation, signed integer values $z(e)$ with $1\le|z(e)|\le4$ may be used: a negative value is represented by reversing that edge and taking its absolute value. Values are scalar integers, not vectors, and conservation is exact, not merely a congruence. There are no sources, sinks, externally prescribed demands, capacities, embedding, degree restrictions or construction-time requirements. The proposition is universal over finite graphs, with the orientation and values allowed to depend on the graph.
--
--   Supply a complete mathematically correct proof checked in Lean of this universal existence proposition, or a Lean-checked proof of its logical negation: there exists a finite loopless bridgeless undirected multigraph $G$ such that for every orientation $D$ and every assignment $f:E(G)\to\{1,2,3,4\}$, at least one vertex violates the integer conservation equality. A negative answer must prove both the graph hypotheses and the nonexistence of every permitted flow; failure of one orientation, one search method or a finite collection of trial assignments is insufficient unless it establishes that universal nonexistence. A positive answer must cover every size and all allowed parallel edges and components. A 6-flow, an assertion only for graphs with an additional restriction, or a statement conditional on an unproved conjecture does not settle this target. An alternative formulation can qualify only with a Lean-checked implication establishing the exact proposition or its negation. No efficient procedure for constructing the witness is required.
-- source:
--   TCS-7248, Tutte’s 5-flow conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7248. Gérard Cornuéjols; Siyue Liu; R. Ravi Approximately Packing Dijoins via Nowhere-Zero Flows, Combinatorica 45, article 32, published 2 June 2025; full published PDF pp. 2–3 definitions and Theorems 1/3; §2.2 pp. 6–7 Conjecture 3 and Theorem 5. The 1981 Seymour and 1983 Younger results are recalled here; their original proofs were not independently inspected. https://link.springer.com/article/10.1007/s00493-025-00159-x. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS7248).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7248 :
    Atlas500.GroupC.TCS7248 := by sorry
