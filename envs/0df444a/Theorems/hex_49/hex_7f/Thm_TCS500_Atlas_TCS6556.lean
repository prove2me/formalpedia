-- Prove2me | Theorems.hex_49.hex_7f.Thm_TCS500_Atlas_TCS6556
-- name    : TCS500.Atlas.TCS6556
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:55.464933+00:00
-- url     : https://prove2.me/theorems/497f44ce-e0b0-5318-b231-1e1e68325eeb
-- title:
--   Directed reachability with nearly linear memory and polylogarithmic passes (TCS-6556)
-- statement:
--   Do there exist constants a,b,C and a uniform randomized streaming algorithm that decides directed s–t reachability on every n-vertex graph using at most $Cn(\log (n+2))^{a}$ bits of memory and $C(\log (n+2))^{b}$ passes, with success probability at least $2/3$ for every adversarially ordered edge stream?
--
--   The input is a finite simple directed graph on the labelled vertex set $[n], n\ge 2$, with distinct designated vertices s,t. The algorithm knows n,s,t before reading the edges. Each directed edge occurs once in an insertion-only stream, in an arbitrary order fixed independently of the algorithm’s random bits. Each pass scans this same stream in the same forward order. The input is read-only: there are no adjacency queries, random-access reads, sorting operations on external storage, or writable auxiliary streams. All mutable working storage counts toward the bit bound; fresh independent random bits may be read from a one-way random source. The memory and pass bounds hold on every execution. Computation between successive input items is unrestricted but must terminate; no running-time bound beyond termination is imposed. A yes answer means that there is a directed path from s to t in the input graph. The constants and algorithm are independent of n, the graph, and the edge order.
--
--   Prove that one uniform randomized decision algorithm has simultaneous $O(n \log ^{a}(n+2))$-bit space and $O(\log ^{b}(n+2))$-pass bounds for fixed constants a,b on every execution, and success probability at least $2/3$ on every fixed graph and edge order. Alternatively, prove that no such algorithm and constants exist. Ruling out a fixed pass count, requiring the output of a path, or restricting computation between stream items does not establish the stated negation.
-- source:
--   TCS-6556, Directed reachability with nearly linear memory and polylogarithmic passes, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6556. Sepehr Assadi Recent Advances in Multi-Pass Graph Streaming Lower Bounds, Inherited reference; ACM SIGACT News 54(3), September 2023; discussion of pointer chasing, set chasing, and the directed reachability gap https://par.nsf.gov/servlets/purl/10488812. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean (AtlasA.Stream.TCS6556).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS6556 :
    AtlasA.Stream.TCS6556 := by sorry
