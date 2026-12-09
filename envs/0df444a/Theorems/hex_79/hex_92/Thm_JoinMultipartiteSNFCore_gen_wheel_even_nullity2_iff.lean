-- Prove2me | Theorems.hex_79.hex_92.Thm_JoinMultipartiteSNFCore_gen_wheel_even_nullity2_iff
-- name    : JoinMultipartiteSNFCore.gen_wheel_even_nullity2_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:48.206676+00:00
-- url     : https://prove2.me/theorems/799210f3-041a-5502-af8b-a77a84b215ab
-- title:
--   Gen wheel even nullity2 iff: 14. Theorem 4.1(ii): Complete Diophantine classification of nullity-2 even wheels:
-- statement:
--   14. Theorem 4.1(ii): Complete Diophantine classification of nullity-2 even wheels:
--       (a - 2) * s = 2 * (a - 1) with a >= 1, s >= 2 holds iff (a, s) = (3, 4) or (4, 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_even_nullity2_iff` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L94-L121

theorem JoinMultipartiteSNFCore.gen_wheel_even_nullity2_iff (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a ≥ 2 ∧ (a - 2) * s = 2 * (a - 1)) ↔ ((a = 3 ∧ s = 4) ∨ (a = 4 ∧ s = 3)) := by sorry
