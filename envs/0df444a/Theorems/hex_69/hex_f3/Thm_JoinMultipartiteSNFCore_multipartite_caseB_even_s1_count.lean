-- Prove2me | Theorems.hex_69.hex_f3.Thm_JoinMultipartiteSNFCore_multipartite_caseB_even_s1_count
-- name    : JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:06.879167+00:00
-- url     : https://prove2.me/theorems/69f3fdbd-8d4d-5347-aa90-e04773a7fb12
-- title:
--   Multipartite case B even s1 count: 7. Theorem 3.1(ii), Case B (r2 = 0, even kappa, s = 1): factor count equals N
-- statement:
--   7. Theorem 3.1(ii), Case B (r2 = 0, even kappa, s = 1): factor count equals N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L50-L54

theorem JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count (N k r1 : Nat)
    (hk : k = r1 + 1) (hN : N ≥ r1 + 2) :
    (k - 1) + (N - 2 - r1 + 1) + 1 = N := by sorry
