-- Prove2me | Theorems.hex_c6.hex_b5.Thm_TCS500_Atlas_TCS7404
-- name    : TCS500.Atlas.TCS7404
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:40.837642+00:00
-- url     : https://prove2.me/theorems/c6b5158e-0c2c-54ec-85fd-421e170b2cab
-- title:
--   Exact uniform spanning-tree sampling in linear time (TCS-7404)
-- statement:
--   Is there a uniform randomized word-RAM algorithm that, on every connected simple unweighted undirected graph G with m edges, outputs an exactly uniform spanning tree in expected $O(m)$ total time?
--
--   The graph has n≥1 labelled vertices and is supplied by adjacency lists with every undirected edge represented at both endpoints. For n=1 the algorithm returns the empty tree in O(1) time; the asymptotic bound is O(m+1). A spanning tree is an acyclic connected subset of n−1 input edges. Let T(G) be the finite set of all such subsets. Exact uniformity means that for every H∈T(G), the output probability equals 1/|T(G)|.
--
--   Use a uniform word RAM with word width $w=\Theta(\log(n+2))$ large enough for graph addresses. Use the [integer word instructions](https://vaclavrozhon.github.io/atlas/definitions.html#ram) at width $w$. A fresh independent uniform word costs one step. Unbounded exact real arithmetic is unavailable. The algorithm terminates almost surely, always returns a valid spanning tree, and has expected cost at most C(m+1) on each fixed input, for one absolute C. Reading or transforming the graph, preprocessing, random-number generation and writing all tree edges are charged. Rejection sampling is allowed and its work is counted. There is no total-variation tolerance, failure symbol or conditioning on successful runs in the output specification. Weighted graphs are outside this card’s target.
--
--   Choose the word width as $B\lceil\log_2(n+2)\rceil$, with one fixed integer $B\ge2$ chosen with the sampler. Store $n,m$, the cumulative offsets of the lists, and their concatenated one-based neighbor labels. The output gives the two endpoints of each tree edge; either orientation and any order are allowed.
--
--   Give a complete Lean-checked sampler with proofs of exact uniformity, almost-sure termination and the expected linear bound, or a complete impossibility proof in this model. An almost-linear m^(1+o(1)) runtime is insufficient. A distribution within small total variation distance is also insufficient, even if its computational bound is linear.
-- source:
--   TCS-7404, Exact uniform spanning-tree sampling in linear time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7404. Aaron Schild An Almost-Linear Time Algorithm for Uniform Random Spanning Tree Generation, Abstract and separate exact/approximate sampling theorems; STOC 2018. https://arxiv.org/abs/1711.06455. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/WordGraphs.lean (Atlas500.GroupC.TCS7404).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS7404 :
    Atlas500.GroupC.TCS7404 := by sorry
