-- Prove2me | Theorems.hex_57.hex_96.Thm_GraphProductCore_blowup_decoupling_dim
-- name    : GraphProductCore.blowup_decoupling_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:47:48.746976+00:00
-- url     : https://prove2.me/theorems/5796bf69-79b4-5aec-95cb-c0252b54c053
-- title:
--   Blowup decoupling dim: 5. Blow-up G[H_0] (m >= 2) reduction dimension balance: n*(m - 2) + 2*n = n*m
-- statement:
--   5. Blow-up G[H_0] (m >= 2) reduction dimension balance: n*(m - 2) + 2*n = n*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.blowup_decoupling_dim` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L44-L51

theorem GraphProductCore.blowup_decoupling_dim (n m : Nat) (hm : 2 ≤ m) :
    n * (m - 2) + 2 * n = n * m := by sorry
