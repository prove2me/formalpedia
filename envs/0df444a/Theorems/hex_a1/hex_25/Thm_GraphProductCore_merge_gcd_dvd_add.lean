-- Prove2me | Theorems.hex_a1.hex_25.Thm_GraphProductCore_merge_gcd_dvd_add
-- name    : GraphProductCore.merge_gcd_dvd_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:10:00.117709+00:00
-- url     : https://prove2.me/theorems/a125e46a-1ef1-5b80-9bbd-cf01e064b73d
-- title:
--   Merge gcd dvd add: 16. Prime divisibility preservation for product SNF merging: g | a -> g | b -> g | (a + b)
-- statement:
--   16. Prime divisibility preservation for product SNF merging: g | a -> g | b -> g | (a + b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.merge_gcd_dvd_add` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L123-L126

theorem GraphProductCore.merge_gcd_dvd_add (g a b : Nat) (ha : g ∣ a) (hb : g ∣ b) :
    g ∣ (a + b) := by sorry
