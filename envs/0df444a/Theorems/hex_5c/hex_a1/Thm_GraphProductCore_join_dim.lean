-- Prove2me | Theorems.hex_5c.hex_a1.Thm_GraphProductCore_join_dim
-- name    : GraphProductCore.join_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:56:49.36936+00:00
-- url     : https://prove2.me/theorems/5ca1b01b-00ae-535d-a588-2273a1efadb5
-- title:
--   Join dim: 9. Universal coprime join G v H dimension balance (n >= 1, m >= 1):
-- statement:
--   9. Universal coprime join G v H dimension balance (n >= 1, m >= 1):
--       1 + 1 + (n - 1) + (m - 1) = n + m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.join_dim` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L82-L86

theorem GraphProductCore.join_dim (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 + 1 + (n - 1) + (m - 1) = n + m := by sorry
