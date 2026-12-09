-- Prove2me | Theorems.hex_82.hex_e7.Thm_JoinMultipartiteSNFCore_gen_wheel_gcd_dvd_term2
-- name    : JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:41.754104+00:00
-- url     : https://prove2.me/theorems/82e79529-d834-5df6-b2fc-21971e5f21b0
-- title:
--   Gen wheel gcd dvd term2: 13. Theorem 4.1(ii): Divisibility g = gcd(s, a-1) divides 2*(a-1)
-- statement:
--   13. Theorem 4.1(ii): Divisibility g = gcd(s, a-1) divides 2*(a-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term2` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L89-L92

theorem JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term2 (a s : Nat) :
    Nat.gcd s (a - 1) ∣ 2 * (a - 1) := by sorry
