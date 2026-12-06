-- Prove2me | Theorems.hex_90.hex_54.Thm_ssc_csp_tensor
-- name    : ssc_csp_tensor
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.773958+00:00
-- url     : https://prove2.me/theorems/9054a78a-5558-5d8c-a381-6d465181f819
-- title:
--   Satisfiability is equivalent to a nonzero tensor contraction residue
-- statement:
--   Putting equality predicates on variables and the original constraint circuits on constraints yields a bipartite network with one edge per occurrence. The CSP is satisfiable exactly when its contraction modulo $2^{e+1}$ is nonzero, where $e$ is the number of occurrences. Unused variables need no correction for the decision problem.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, incidence reduction used by Sections 4.2 and 5.2, p. 18

import Definitions.hex_26.hex_99.Def_SscCsp

theorem ssc_csp_tensor {n p e : ℕ} (I : Ssc.IncidenceCsp n p e) :
    Ssc.CspSat I ↔ Ssc.contraction (Ssc.incidenceNetwork I) % 2^(e+1) ≠ 0 := by sorry
