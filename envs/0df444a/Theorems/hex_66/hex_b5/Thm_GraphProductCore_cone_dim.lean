-- Prove2me | Theorems.hex_66.hex_b5.Thm_GraphProductCore_cone_dim
-- name    : GraphProductCore.cone_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:05:38.756666+00:00
-- url     : https://prove2.me/theorems/66b50554-0e35-5053-8c24-c72e39848417
-- title:
--   Cone dim (ARR-2026-7BRYM59J4F8W4BZH)
-- statement:
--   Formalized theorem `GraphProductCore.cone_dim` from **Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and Coprime Join Decomposition** (`ARR-2026-7BRYM59J4F8W4BZH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L108-L110

theorem GraphProductCore.cone_dim (m : Nat) (hm : 1 ≤ m) :
    1 + (m - 1) + 1 = 1 + m := by sorry
