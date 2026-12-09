-- Prove2me | Theorems.hex_8b.hex_cc.Thm_JoinMultipartiteSNFCore_even_kappa_W_even
-- name    : JoinMultipartiteSNFCore.even_kappa_W_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:12.304396+00:00
-- url     : https://prove2.me/theorems/8bccdfa0-e16d-55c6-a633-fc75b8da72e9
-- title:
--   Even kappa W even: 8. Theorem 3.1(ii): Even-kappa determinant term W is even when kappa = 2*q
-- statement:
--   8. Theorem 3.1(ii): Even-kappa determinant term W is even when kappa = 2*q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.even_kappa_W_even` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L56-L59

theorem JoinMultipartiteSNFCore.even_kappa_W_even (q P Q : Nat) :
    2 ∣ (2 * q * P + 2 * Q) := by sorry
