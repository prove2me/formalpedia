-- Prove2me | Theorems.hex_8f.hex_49.Thm_JoinMultipartiteSNFCore_multipartite_caseB_odd_count
-- name    : JoinMultipartiteSNFCore.multipartite_caseB_odd_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:12:55.221855+00:00
-- url     : https://prove2.me/theorems/8f49c9de-0903-5d66-b587-62f7bf27eff8
-- title:
--   Multipartite case B odd count: 5. Theorem 3.1(ii), Case B (r2 = 0, odd kappa): factor count equals N for s >= 1
-- statement:
--   5. Theorem 3.1(ii), Case B (r2 = 0, odd kappa): factor count equals N for s >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_caseB_odd_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L38-L42

theorem JoinMultipartiteSNFCore.multipartite_caseB_odd_count (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 1) (hN : N ≥ r1 + 2 * s) :
    k + (N - 2 * s - r1) + (s - 1) + 1 = N := by sorry
