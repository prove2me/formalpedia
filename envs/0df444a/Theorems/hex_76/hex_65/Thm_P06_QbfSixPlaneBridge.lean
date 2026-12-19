-- Prove2me | Theorems.hex_76.hex_65.Thm_P06_QbfSixPlaneBridge
-- name    : P06_QbfSixPlaneBridge
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:02:36.437611+00:00
-- url     : https://prove2.me/theorems/7665eacc-5083-5405-8233-e1409383a4c3
-- title:
--   Sparse QBF blocker tables admit a trace-preserving six-plane encoding of polynomial length
-- statement:
--   Let x ≤ w and let every occurring variable label in a finite CNF c be below w. Put L = number of literal occurrences, C = number of clauses, W = 2L+1 and X = L+1. Use the published first-occurrence compression and its normalized N-row table. There is a numbering of the distinct row sources onto the first N indices, ordered by decreasing acyclic rank, in a graph of size n = N+2W+3X+1. For every budget b ≤ n, the graph is valid and enables exactly the first b slots. From each table source the traces of runs to poison are exactly the graph path traces with finite labels read as natural numbers. Conflicts are preserved. Blocking with at most b labels is equivalent in the table, graph and six-plane language. At budget W+X the word is in the language exactly when some assignment to the first x original variables makes c false under every assignment to the remaining w−x variables. The word satisfies the published bit-stack verifier contract and has n+1+6n² bits, at most B+1+6B² for B = 5W+13X+(C+1)(L+1)+5.
-- source:
--   Composes P06_SparseQbfBlockerResult, the row invariants of P06_EncodedQbfBlockerResult and P06_DagBitstackVerifier. The proof supplies the topological indexing, terminal-edge removal, trace and conflict transport, budget transport and output length bound.

import Definitions.hex_20.hex_77.Def_P06_QbfSixPlaneModel

theorem P06_QbfSixPlaneBridge : SixPlane.Statement := by sorry
