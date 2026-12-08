-- Prove2me | Theorems.hex_8d.hex_ce.Thm_TCS500_Atlas_TCS6651
-- name    : TCS500.Atlas.TCS6651
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:08.106047+00:00
-- url     : https://prove2.me/theorems/8dce2d52-627b-5533-aee6-9153ef12d756
-- title:
--   Hadwiger’s conjecture (TCS-6651)
-- statement:
--   Is the following proposition true? For every integer $n\ge1$, every simple undirected graph $G$ on $[n]=\{1,\ldots,n\}$, and every integer $t\ge1$, if $\chi(G)\ge t$, then $G$ contains $K_t$ as an ordinary graph minor. Equivalently, $h(G)\ge\chi(G)$ for every such graph, where $h$ is the Hadwiger number defined below.
--
--   The edge set of $G$ is any set of unordered pairs of distinct vertices in $[n]$; there are no loops or parallel edges. For an integer $r\ge1$, a proper $r$-coloring is a map $c:[n]\to\{1,\ldots,r\}$ such that $c(u)\ne c(v)$ for every edge $\{u,v\}$. The chromatic number $\chi(G)$ is the least such $r$; it exists and lies between $1$ and $n$. The graph $K_t$ has $t$ vertices and every possible edge. A $K_t$ minor in $G$ means that there are $t$ pairwise disjoint nonempty vertex sets $B_1,\ldots,B_t$ with both of the following properties: for every $i$, any two vertices of $B_i$ are joined by a finite path of edges of $G$ whose vertices all lie in $B_i$; and for every $i<j$, some edge of $G$ has one endpoint in $B_i$ and one in $B_j$. A singleton is connected. The branch sets may have any sizes, need not cover all vertices, and have no restrictions on extra internal edges or on parity. This is equivalent to obtaining $K_t$ by vertex deletions, edge deletions and edge contractions, discarding loops and merging parallel edges after contraction. It is neither an induced-minor nor an odd-minor requirement. The Hadwiger number $h(G)$ is the largest $t$ admitting these branch sets, so $1\le h(G)\le n$. For $t\ge2$, the proposition equivalently says that absence of a $K_t$ minor implies a proper $(t-1)$-coloring; the $t=1$ assertion holds automatically for a nonempty graph. Relabeling vertices has no effect. The quantifiers impose no connectedness, degree, order or other restriction on $G$, and no running-time bound on finding a coloring or a minor.
--
--   Supply a complete mathematically correct proof checked in Lean of the proposition for all finite nonempty simple undirected graphs and all integers $t\ge1$, or a Lean-checked proof of its logical negation: existence of a finite graph $G$ and integer $t\ge1$ with $\chi(G)\ge t$ and no $t$ branch sets satisfying the definition. A counterexample must certify both the chromatic lower bound and absence of the ordinary clique minor. A proof of $h(G)\ge\chi(G)$ for every graph is an equivalent positive answer. No efficient algorithm is required. A constant-factor or asymptotic coloring bound, a finite list of established values of $t$, a restricted graph class, or a counterexample only to the odd-minor variant does not cover the target.
-- source:
--   TCS-6651, Hadwiger’s conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6651. Chun-Hung Liu; Jason Luo Beyond Halfway to Hadwiger’s Conjecture, Version 2 submitted 9 September 2026 (first version 6 September); full PDF §1, Theorem 1.1 and footnote 1 on page 1, and §2 natural-log convention on page 2; version history checked 14 September. https://arxiv.org/abs/2609.06867v2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Hadwiger/Card.lean (TCS500.Hadwiger.Statement).

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring

theorem TCS500.Atlas.TCS6651 :
    ∀ (n : Nat), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) (t : Nat), 1 ≤ t →
    t ≤ G.chromaticNumber.toNat → 
      ∃ B : Fin t → Set (Fin n),
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ v ∈ B i, ∃ w ∈ B j, G.Adj v w) := by sorry
