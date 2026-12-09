-- Prove2me | Theorems.hex_cf.hex_de.Thm_JoinMultipartiteSNFCore_gen_wheel_gcd_dvd_term1
-- name    : JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:36.210233+00:00
-- url     : https://prove2.me/theorems/cfde51a6-42de-51c7-99f1-266633c983c8
-- title:
--   Gen wheel gcd dvd term1: 12. Theorem 4.1(ii): Divisibility g = gcd(s, a-1) divides (a-2)*s for a >= 2
-- statement:
--   12. Theorem 4.1(ii): Divisibility g = gcd(s, a-1) divides (a-2)*s for a >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term1` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L84-L87

theorem JoinMultipartiteSNFCore.gen_wheel_gcd_dvd_term1 (a s : Nat) :
    Nat.gcd s (a - 1) ∣ (a - 2) * s := by sorry
