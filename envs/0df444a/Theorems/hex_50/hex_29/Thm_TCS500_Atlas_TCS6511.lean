-- Prove2me | Theorems.hex_50.hex_29.Thm_TCS500_Atlas_TCS6511
-- name    : TCS500.Atlas.TCS6511
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:20.816353+00:00
-- url     : https://prove2.me/theorems/50293779-bef4-57ec-8837-06d3b98e8f6f
-- title:
--   Deterministic Exact Matching (TCS-6511)
-- statement:
--   Do there exist a deterministic Turing machine $A$, a real constant $K>0$ and an integer $d\ge1$ such that, for every explicitly given finite simple undirected graph $G=(V,E)$ with an even number $n\ge0$ of vertices, every red-edge subset $R\subseteq E$, and every integer $0\le k\le n/2$, the machine halts within $K(N+1)^d$ steps and outputs YES exactly when
--
--
--   $$
--
--    \exists M\subseteq E:\qquad
--    \bigl(\forall v\in V,\ |\{e\in M:v\in e\}|=1\bigr)
--    \quad\text{and}\quad |M\cap R|=k?
--
--   $$
--
--
--   Here $N$ is the input bit length under the explicit encoding below. No bipartition is promised.
--
--   Vertices are labelled $1,\ldots,n$, and an edge is an unordered pair of distinct vertices. Loops and parallel edges are excluded. Every edge is either red, meaning it belongs to $R$, or blue, meaning it belongs to $E\setminus R$. The graph, all its edges and their colours are given explicitly, not through an oracle or a succinct circuit. One fixed encoding uses a length-prefixed binary header and a list of adjacency records, one for each vertex including isolated vertices, with neighbour labels and colour bits; each undirected edge has consistent entries at both endpoints. The integer $k$ is in binary. The encoding contains all $n$ vertex records, so its length is at least $n$; a binary header alone does not describe exponentially many unlisted vertices.
--
--   A matching is a subset of edges no two of which share a vertex. It is perfect if every vertex belongs to one of its edges, equivalently the degree condition in the formula. Every perfect matching then has $n/2$ edges. The requested count is exactly $k$ red edges, rather than at least $k$, at most $k$ or a count congruent to $k$ modulo an integer. On the empty graph, the empty matching is perfect and the allowed input $k=0$ has answer YES.
--
--   The machine is one uniform finite classical multitape Turing program; all bit operations, reading, auxiliary computation and output count toward its running time. It has no random bits, nonuniform advice or external oracle. The same $A,K,d$ must work on every input size, colour pattern and allowed $k$, with no error. Malformed encodings, odd vertex counts and out-of-range values of $k$ can be rejected as invalid inputs in polynomial time. The graph may be disconnected, nonplanar and nonbipartite, with arbitrary degrees.
--
--   The required output is a decision bit; computing the number of matchings is not requested. Polynomial time means membership of this explicitly encoded decision language in the class $\mathrm{P}$. Only sequential polynomial time is sought; a polylogarithmic-depth parallel algorithm is not required. The statement is unconditional: no computational hardness or derandomization assumption is supplied.
--
--   Give a complete Lean-checked proof that the stated deterministic algorithm and common polynomial bound exist, or a complete Lean-checked proof that this decision language does not belong to $\mathrm{P}$.
--
--   A positive answer must cover both YES and NO instances on all finite simple graphs. A randomized polynomial-time procedure, nonuniform circuit family, special graph class, exact-parity test or algorithm with a small red-count or matching-size error does not by itself suffice. A conditional lower bound or a barrier to one algebraic approach is not an unconditional negative answer. No numerical approximation tolerance applies.
-- source:
--   TCS-6511, Deterministic Exact Matching, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6511. Nicolas El Maalouly Exact Matching: Algorithms and Related Problems, Introduction and Section 1.1, pp. 29:1–3; exact problem box and deterministic general-graph question https://doi.org/10.4230/LIPIcs.STACS.2023.29. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS6511).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS6511 :
    Atlas500.GroupC.TCS6511 := by sorry
