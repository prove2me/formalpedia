-- Prove2me | Theorems.hex_4b.hex_84.Thm_GraphProductCore_join_complete_order
-- name    : GraphProductCore.join_complete_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:01:33.100085+00:00
-- url     : https://prove2.me/theorems/4b848456-ad27-512e-ae13-577cb28951ca
-- title:
--   Join complete order: 12. K_n v K_m = K_{n+m} exact degree/order identities
-- statement:
--   12. K_n v K_m = K_{n+m} exact degree/order identities.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.join_complete_order` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L98-L101

theorem GraphProductCore.join_complete_order (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n - 1) + (m - 1) + 2 = n + m := by sorry
