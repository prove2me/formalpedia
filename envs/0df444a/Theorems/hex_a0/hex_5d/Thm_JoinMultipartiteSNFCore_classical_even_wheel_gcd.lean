-- Prove2me | Theorems.hex_a0.hex_5d.Thm_JoinMultipartiteSNFCore_classical_even_wheel_gcd
-- name    : JoinMultipartiteSNFCore.classical_even_wheel_gcd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:14:17.68805+00:00
-- url     : https://prove2.me/theorems/a05daf02-9b25-5fe6-adf9-a589a1b6ad3c
-- title:
--   Classical even wheel gcd: 19. Theorem 4.1(ii): Classical wheel K_1 v C_{2s} recovers SNF = diag(1^{2s-2}, s, s, 0)
-- statement:
--   19. Theorem 4.1(ii): Classical wheel K_1 v C_{2s} recovers SNF = diag(1^{2s-2}, s, s, 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.classical_even_wheel_gcd` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L183-L186

theorem JoinMultipartiteSNFCore.classical_even_wheel_gcd (s : Nat) :
    Nat.gcd s (1 - 1) = s := by sorry
