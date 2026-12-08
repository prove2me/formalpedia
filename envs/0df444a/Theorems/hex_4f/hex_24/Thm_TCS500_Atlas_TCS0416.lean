-- Prove2me | Theorems.hex_4f.hex_24.Thm_TCS500_Atlas_TCS0416
-- name    : TCS500.Atlas.TCS0416
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:00.047573+00:00
-- url     : https://prove2.me/theorems/4f24e85a-01d4-5f6c-a749-a379861806d2
-- title:
--   Polygon visibility graph recognition (TCS-0416)
-- statement:
--   Is there a deterministic polynomial-time algorithm that, given a finite simple undirected graph $G$ on $\{1,\ldots,n\}$ and a cyclic order $C=(v_1,\ldots,v_n)$ of its vertices, decides whether some simple polygon with these labelled vertices in boundary order $C$ has visibility graph exactly $G$? Here $n\geq3$, the graph is given by its complete adjacency matrix and the cyclic order by an explicit list. Both visible and nonvisible pairs must be realized, and the polygon has no holes or additional vertices.
--
--   A realization assigns distinct points $p_i\in\mathbb R^2$ to the labels. The union of the segments $[p_{v_i},p_{v_{i+1}}]$, with indices cyclic modulo $n$, must be a simple closed polygonal curve: consecutive segments meet only at their common endpoint and nonconsecutive segments are disjoint. Let $P$ be this curve together with its bounded complementary component. Vertices $i\ne j$ are visible exactly when the entire closed segment $[p_i,p_j]$ is contained in $P$. Visibility along the boundary is allowed, including through other labelled collinear vertices; redundant collinear boundary vertices are permitted as long as the curve remains simple. This closed-region convention is explicit and no general-position promise is imposed. The graph must contain every edge of the specified boundary cycle, otherwise the answer is no. Malformed matrices, a nonsymmetric matrix, loops, a nonpermutation order or $n<3$ are rejected. The input is a binary encoding of the full matrix and list, of length $N$; one uniform deterministic multitape Turing machine must decide correctly in at most $K(N+1)^a$ steps for fixed $K,a$. Real coordinates are existential mathematical witnesses, with no rationality, grid-size or bit-length restriction. The requested algorithm returns a Boolean answer and need not produce coordinates.
--
--   Give a complete Lean-checked proof that the language of realizable graph/order pairs belongs to $\mathrm{P}$, or that it does not, for the exact polygon and visibility conventions above. A positive answer must establish correctness and a polynomial worst-case bit-time bound for one uniform decision algorithm on every encoding. A negative answer must rule out every such algorithm; an NP-hardness or $\exists\mathbb R$-hardness result alone does not prove nonmembership in $\mathrm{P}$ without the corresponding separation. A necessary graph condition, recognition of a special polygon class, or recognition with extra geometric data is insufficient.
-- source:
--   TCS-0416, Polygon visibility graph recognition, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0416. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke (editors) The Open Problems Project: Visibility Graph Recognition, Problem 17, statement with supplied Hamiltonian cycle; revision 2 August 2001. https://topp.openproblem.net/p17. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Polyhedra.lean (Atlas500.B.tcs0416).

import Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry

theorem TCS500.Atlas.TCS0416 :
    Atlas500.B.tcs0416 := by sorry
