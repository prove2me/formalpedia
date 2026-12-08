-- Prove2me | Theorems.hex_c6.hex_ed.Thm_TCS500_Atlas_TCS0478
-- name    : TCS500.Atlas.TCS0478
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:32.911292+00:00
-- url     : https://prove2.me/theorems/c6ed60a5-bb9c-552c-802c-f8bef48ebdb0
-- title:
--   Dynamic APSP with edge-linear updates (TCS-0478)
-- statement:
--   For every fixed integer $c\ge1$, do there exist integers $a,d\ge1$ and $B\ge c+3$, a real constant $K\ge1$, and one uniform deterministic word-RAM data structure with the following guarantees for every $n\ge2$ and supplied integer capacity $n\le m\le n^2$?
--
--   The data structure maintains a simple directed graph on the fixed vertex set $\{1,\ldots,n\}$, with at most $m$ live edges and edge weights in $\{1,\ldots,n^c\}$, under online single-edge insertions, deletions and weight changes. It returns the exact current distance for every queried ordered vertex pair. Write $\ell=\log_2(n+2)$. Preprocessing an arbitrary initial graph uses at most $Kn^d$ instructions, and space is at most $Kn^d$ words at every time. Every individual query uses at most $K\ell^a$ instructions. After preprocessing, every finite valid sequence containing $U$ updates and $Q$ queries uses at most
--
--
--   $$
--
--   K\bigl(Um\ell^a+Q\ell^a\bigr)
--
--   $$
--
--
--   instructions in total. The constants and program may depend on $c$, but not on $n,m$, the initial graph or the operation sequence.
--
--   The initial graph is explicitly given as a list of ordered endpoint pairs and integer weights, together with $n$ and $m$. There are no self-loops, and each ordered pair has at most one edge. An insertion supplies an absent edge and its allowed weight, a deletion names a present edge, and a weight change supplies a new allowed weight for a present edge. Every resulting graph must have at most the fixed supplied capacity $m$ edges. The algorithm must support all such valid sequences, however long. The value $m$ is neither the number of updates nor the current number of edges.
--
--   A query supplies $s,t\in\{1,\ldots,n\}$ and requests the minimum sum of edge weights along a directed path from $s$ to $t$, with distance zero when $s=t$ and a distinguished symbol $\infty$ when no path exists. Positive weights imply that every finite distance is at most $(n-1)n^c$. The output is this one distance, not a shortest path or a full matrix. Every answer must be correct. Operations arrive one at a time, and each must finish before the next is supplied; future operations are unavailable.
--
--   For a given $n$, a machine word has exactly $w=B\lceil\log_2(n+2)\rceil$ bits. Memory is indexed by unsigned words, and $B$ must also be large enough to address the allowed $Kn^d$ words. Unit-cost instructions are word reads and writes, unsigned comparisons and conditional branching, addition, subtraction and multiplication modulo $2^w$, unsigned integer quotient and remainder with nonzero divisor, bitwise Boolean operations, and logical shifts. A shift by at least $w$ returns zero. Finite distances and the infinity marker must have an unambiguous constant-word encoding. Arithmetic on larger integers must be implemented and charged through these operations. The program is finite and independent of $n,m$; it receives no advice or uncharged precomputed tables.
--
--   Preprocessing includes reading and constructing all initial data. After it finishes, the displayed total bound applies to every finite prefix, including prefixes with no updates or no queries. There is no extra additive $n^d$ allowance in that post-preprocessing bound. Individual updates may exceed their amortized charge, but each query also satisfies the stated worst-case bound, regardless of the preceding operations. All instruction counts include maintenance work and any rebuilding performed during the operation sequence. The space bound applies throughout preprocessing and all operations.
--
--   Give a complete mathematically correct Lean-checked proof of the quantified existence statement or its logical negation. A positive answer must specify a uniform deterministic data structure for every fixed $c$, prove all exact query answers and the capacity-sensitive bounds for every allowed graph and operation prefix, and account for word size and polynomial space.
--
--   A negative answer must disprove the existence proposition in the stated model; a result conditional on an unproved complexity hypothesis remains a conditional obstruction and must identify that assumption. An update bound near $n^2$ only has the requested dependence on $m$ for sufficiently dense graphs. Approximate distances, offline sequences, planar graphs, insertion-only updates, or an amortized query bound alone do not establish the stated target. The fact that one edge change alters many pairwise distances is not by itself a lower bound on an implicit distance oracle.
-- source:
--   TCS-0478, Dynamic APSP with edge-linear updates, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0478. Monika Henzinger (problem contributor) Scalable Data Structures — Dynamic All Pairs Shortest Paths, Dagstuhl Seminar 21071, §5.2, printed p.22 https://doi.org/10.4230/DagRep.11.1.1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Online.lean (TCS500.Full.D.dynamicAPSP).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS0478 :
    TCS500.Full.D.dynamicAPSP := by sorry
