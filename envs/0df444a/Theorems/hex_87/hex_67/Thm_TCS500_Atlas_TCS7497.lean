-- Prove2me | Theorems.hex_87.hex_67.Thm_TCS500_Atlas_TCS7497
-- name    : TCS500.Atlas.TCS7497
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:40.40009+00:00
-- url     : https://prove2.me/theorems/8767b905-6851-5149-8391-5e0873fc1d9e
-- title:
--   Sorting-bound external-memory breadth-first search (TCS-7497)
-- statement:
--   Can exact single-source unweighted distances in every undirected graph be computed in O(S(n+m)) external-memory I/Os, even when M<n?
--
--   Use the single-disk external-memory model with an internal store of M records and transfer blocks of B consecutive records, for all integers B≥1,M≥2B. One I/O reads or writes one block; all input reads, preprocessing transfers and output writes count. Records have a constant number of fields; vertex identifiers and pointers have O(log(n+m+2)) bits. Records and numeric fields are indivisible: no packing arbitrarily many labels or weights into one field, and no decoding such packed information by arithmetic. Internal comparison, copying, address calculation and permitted numeric arithmetic on resident fields are free, but internal storage remains M records. Use at most (n+m)^{O(1)} external records and a uniform deterministic algorithm knowing M,B. Let N=n+m and S(N)=max{1,N/B}·max{1,log_{M/B}(max{1,N/B})}; the max conventions include small inputs. The bound sought is O(S(N)) I/Os with an absolute constant for every permitted M,B, including M<n. Input is a contiguous vertex list and an arbitrarily ordered edge list for a simple undirected graph on [n], plus source s. Output is one record per vertex with its distance from s, using +∞ for unreachable vertices; no explicit list of every shortest path is required. Every edge has length one. Distances are integers in {0,…,n−1} or +∞, fitting one numeric field. Temporary numeric values and indices have O(log(n+m+2)) bits. The input may be disconnected and output records may be in any order provided every vertex is identified.
--
--   Give a complete Lean-checked algorithm and proof of all stated guarantees, or prove the precise target impossible. A lower bound assuming an additional complexity hypothesis settles the negative answer only if that hypothesis is also proved.
-- source:
--   TCS-7497, Sorting-bound external-memory breadth-first search, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7497. Kurt Mehlhorn; Ulrich Meyer External-Memory Breadth-First Search with Sublinear I/O, Abstract and Section 1, external versus semi-external models. https://people.mpi-inf.mpg.de/~mehlhorn/ftp/ExternalBFS.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StructuresExtra.lean (TCS500.Full.D.Extra.External.bfs).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS7497 :
    TCS500.Full.D.Extra.External.bfs := by sorry
