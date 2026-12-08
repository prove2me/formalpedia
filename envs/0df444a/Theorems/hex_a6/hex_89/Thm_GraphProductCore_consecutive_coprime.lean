-- Prove2me | Theorems.hex_a6.hex_89.Thm_GraphProductCore_consecutive_coprime
-- name    : GraphProductCore.consecutive_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:00:04.312744+00:00
-- url     : https://prove2.me/theorems/a68962e0-826d-52c9-a873-bbfec815b567
-- title:
--   Consecutive coprime: 11. Consecutive vertex orders are always coprime: gcd(n, n + 1) = 1
-- statement:
--   11. Consecutive vertex orders are always coprime: gcd(n, n + 1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.consecutive_coprime` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L93-L96

theorem GraphProductCore.consecutive_coprime (n : Nat) :
    Nat.gcd n (n + 1) = 1 := by sorry
