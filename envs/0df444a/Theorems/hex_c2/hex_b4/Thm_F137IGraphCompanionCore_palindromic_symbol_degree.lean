-- Prove2me | Theorems.hex_c2.hex_b4.Thm_F137IGraphCompanionCore_palindromic_symbol_degree
-- name    : F137IGraphCompanionCore.palindromic_symbol_degree
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:08:48.57012+00:00
-- url     : https://prove2.me/theorems/c2b43c45-32cf-5c54-abbf-02a9ea13db76
-- title:
--   Palindromic symbol degree: 15. General I(n, j, k) symbol degree: 2*(j + k) splits evenly around the midpoint j + k
-- statement:
--   15. General I(n, j, k) symbol degree: 2*(j + k) splits evenly around the midpoint j + k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.palindromic_symbol_degree` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L95-L96

theorem F137IGraphCompanionCore.palindromic_symbol_degree (j k : Nat) :
    (j + k) + (j + k) = 2 * (j + k) := by sorry
