-- Prove2me | Theorems.hex_9b.hex_6e.Thm_TCS500_Atlas_TCS0377
-- name    : TCS500.Atlas.TCS0377
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:28.143974+00:00
-- url     : https://prove2.me/theorems/9b6e77c3-b711-54de-926c-bfc209349706
-- title:
--   Linear-size universal point sets for planar graphs (TCS-0377)
-- statement:
--   Does there exist a universal real constant $C>0$ such that, for every integer $n\ge1$, some set $U_n\subset\mathbb R^2$ of at most $Cn$ distinct points supports a crossing-free straight-line drawing of every simple planar graph on $n$ vertices?
--
--   The point set $U_n$ is chosen as a function of $n$ before the graph is supplied. For each finite simple undirected planar graph $G$ with vertex set $[n]$, there must be an injective map $\phi:V(G)\to U_n$. Every edge is drawn as the closed line segment between its endpoint images. Two edge segments may intersect only at the image of a shared endpoint, and the relative interior of an edge may contain no vertex image. Unused points in $U_n$ are allowed. The injection may depend on $G$; the same prescribed correspondence of labels to points is not required. The graph need not have a prescribed planar embedding. Coordinates are arbitrary reals, and no grid-size, computability or runtime constraint is imposed. A planar graph means one admitting a plane embedding by arcs with these same incidence and nonintersection requirements.
--
--   Give a complete Lean-checked proof that a constant $C>0$ and sets $U_n$ with the stated universal drawing property exist for every $n$, or prove the logical negation in Lean: for every $C>0$, some $n$ has the property that every point set of size at most $Cn$ fails to support at least one simple planar graph on $n$ vertices. The point set precedes the graph in the quantifiers, and each successful drawing may choose its own vertex assignment.
-- source:
--   TCS-0377, Linear-size universal point sets for planar graphs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0377. The Open Problems Project The Open Problems Project: Smallest Universal Set of Points for Planar Graphs, Problem 45, statement and point-set convention. https://topp.openproblem.net/p45. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean (Atlas500.B.tcs0377).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS0377 :
    Atlas500.B.tcs0377 := by sorry
