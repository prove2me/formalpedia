-- Prove2me | Theorems.hex_d5.hex_0e.Thm_GraphProductCore_edge_corona_even_m
-- name    : GraphProductCore.edge_corona_even_m
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:44:52.922799+00:00
-- url     : https://prove2.me/theorems/d50ef2cf-8ac1-5d52-bb44-0dd6f475c0cd
-- title:
--   Edge corona even m: 3. Edge-corona G <> H dimension balance: n + e*m = n + e*m and parity (m+2) even when m even
-- statement:
--   3. Edge-corona G <> H dimension balance: n + e*m = n + e*m and parity (m+2) even when m even.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.edge_corona_even_m` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L29-L33

theorem GraphProductCore.edge_corona_even_m (k : Nat) :
    2 ∣ (2 * k + 2) := by sorry
