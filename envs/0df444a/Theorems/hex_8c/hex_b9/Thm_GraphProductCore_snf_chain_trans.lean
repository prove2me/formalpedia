-- Prove2me | Theorems.hex_8c.hex_b9.Thm_GraphProductCore_snf_chain_trans
-- name    : GraphProductCore.snf_chain_trans
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:12:30.270045+00:00
-- url     : https://prove2.me/theorems/8cb93fa4-7386-5d9e-88a6-1a28c86b5d9d
-- title:
--   Snf chain trans: 17. Divisibility transitivity used across all 4 product chains
-- statement:
--   17. Divisibility transitivity used across all 4 product chains.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.snf_chain_trans` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L128-L131

theorem GraphProductCore.snf_chain_trans (a b c : Nat) (h1 : a ∣ b) (h2 : b ∣ c) :
    a ∣ c := by sorry
