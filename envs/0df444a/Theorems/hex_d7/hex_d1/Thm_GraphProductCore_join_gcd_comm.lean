-- Prove2me | Theorems.hex_d7.hex_d1.Thm_GraphProductCore_join_gcd_comm
-- name    : GraphProductCore.join_gcd_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:57:29.587244+00:00
-- url     : https://prove2.me/theorems/d7d12724-884d-5d72-a6f0-f9388a8cbab2
-- title:
--   Join gcd comm: 10. Coprime join symmetry: gcd(n, m) = gcd(m, n)
-- statement:
--   10. Coprime join symmetry: gcd(n, m) = gcd(m, n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.join_gcd_comm` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L88-L91

theorem GraphProductCore.join_gcd_comm (n m : Nat) :
    Nat.gcd n m = Nat.gcd m n := by sorry
