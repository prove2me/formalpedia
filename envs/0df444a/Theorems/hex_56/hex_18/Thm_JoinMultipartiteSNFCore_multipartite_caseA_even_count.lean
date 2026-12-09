-- Prove2me | Theorems.hex_56.hex_18.Thm_JoinMultipartiteSNFCore_multipartite_caseA_even_count
-- name    : JoinMultipartiteSNFCore.multipartite_caseA_even_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:12:48.796917+00:00
-- url     : https://prove2.me/theorems/56185d06-eae0-5356-bfe1-5835925debc2
-- title:
--   Multipartite case A even count: 4. Theorem 3.1(ii), Case A (r2 >= 1, even kappa): factor count equals N
-- statement:
--   4. Theorem 3.1(ii), Case A (r2 >= 1, even kappa): factor count equals N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_caseA_even_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L32-L36

theorem JoinMultipartiteSNFCore.multipartite_caseA_even_count (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    (k - 1) + (N - 2 * (r2 + s) - r1 + 2) + s + (r2 - 1) = N := by sorry
