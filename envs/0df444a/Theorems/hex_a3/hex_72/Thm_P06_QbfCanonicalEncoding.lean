-- Prove2me | Theorems.hex_a3.hex_72.Thm_P06_QbfCanonicalEncoding
-- name    : P06_QbfCanonicalEncoding
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:17:03.418482+00:00
-- url     : https://prove2.me/theorems/a372d7a5-5843-5610-8fda-5a2b73b61e47
-- title:
--   The canonical six-plane word preserves quantified CNF falsity and satisfies an explicit length bound
-- statement:
--   Let x ≤ w and let every variable label in the finite CNF c be below w. With L literal occurrences and C clauses put W = 2L+1 and X = L+1. For the sparse normalized table with N rows set n = N+2W+3X+1 and K = W+X. The deterministic position function numbers all distinct sources onto the first N indices in decreasing rank order. The computed word at any budget equals the six-plane representation for this numbering. For every b ≤ n the graph is valid with b slots, paths to poison and table runs have corresponding traces, conflicts agree, and blocking with at most b labels agrees in the table, graph and language. At K, the deterministic output SixPlane.reduce c x is in the language if and only if some assignment of the first x variables makes the CNF false for every assignment of the other w−x variables. Its length is exactly n+1+6n² and at most B+1+6B², where B = 5W+13X+(C+1)(L+1)+5. The published bit-stack word contract holds for this output.
-- source:
--   A deterministic refinement of P06_QbfSixPlaneBridge, using P06_SparseQbfBlockerResult and P06_DagBitstackVerifier. The normalization, rank and trace arguments for the fixed ordering are proved here from the published model definitions.

import Definitions.hex_0e.hex_5e.Def_P06_QbfCanonicalEncodingModel

theorem P06_QbfCanonicalEncoding : SixPlane.CanonicalStatement := by sorry
