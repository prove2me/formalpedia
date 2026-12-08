-- Prove2me | Theorems.hex_8f.hex_97.Thm_TCS500_Atlas_TCS7216
-- name    : TCS500.Atlas.TCS7216
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:52.891344+00:00
-- url     : https://prove2.me/theorems/8f97258d-a45a-57c3-abb8-9f373bf1d79e
-- title:
--   Vertex reconstruction conjecture (TCS-7216)
-- statement:
--   For every integer $n\ge 3$ and every pair of finite simple undirected graphs G,H on n vertices, does equality $D(G)=D(H)$ of their vertex decks imply that G and H are isomorphic?
--
--   A finite simple undirected graph $G=(V,E)$ has a finite vertex set V and an edge set E consisting of unordered two-element subsets of V; there are no loops or parallel edges. An isomorphism from G to H is a bijection $f:V(G)\to V(H)$ such that $\{u,v\}$ is an edge of G if and only if $\{f(u),f(v)\}$ is an edge of H. Write $[G]$ for its isomorphism class. For $v\in V(G), G- v$ is the induced graph on $V(G)\setminus \{v\}$: remove v and exactly the edges incident with v. Define $D(G)$ to be the multiset $\{[G- v]:v\in V(G)\}$, with one entry for every deleted vertex. Thus $D(G)=D(H)$ means that for each isomorphism class K of graphs on $n- 1$ vertices, the number of vertices v with $[G- v]=K$ equals the corresponding number for H. Each entry forgets all original vertex labels, including the identity of the deleted vertex; repeated isomorphism classes retain their multiplicities. All graphs, including disconnected graphs and graphs with isolated vertices, are included. The question is a structural uniqueness statement and imposes no running-time requirement on an algorithm.
--
--   Prove that equal vertex decks imply isomorphism for every $n\ge 3$, or refute the conjecture by exhibiting two nonisomorphic finite simple undirected graphs with $n\ge 3$ and identical decks, with proofs of those properties.
-- source:
--   TCS-7216, Vertex reconstruction conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7216. Brendan D. McKay Reconstruction of Small Graphs and Digraphs, Version 4, 2 January 2022; abstract, Section 1 and Section 3. Exhaustive reconstruction results through 13 vertices; computations not rerun. https://arxiv.org/abs/2102.01942v4. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS7216).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7216 :
    Atlas500.GroupC.TCS7216 := by sorry
