-- Prove2me | Theorems.hex_da.hex_9c.Thm_F136SymmetricDesignLeviCore_levi_dist_odd_core_dim
-- name    : F136SymmetricDesignLeviCore.levi_dist_odd_core_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:12:48.777384+00:00
-- url     : https://prove2.me/theorems/da9ca3b3-2723-56c9-be78-73a4e7eacd2b
-- title:
--   Levi dist odd core dim: 14. Distance matrix odd-prime collapsed dimension balance (v >= 3): (v - 1) + (v - 2) + 3 = 2*v
-- statement:
--   14. Distance matrix odd-prime collapsed dimension balance (v >= 3): (v - 1) + (v - 2) + 3 = 2*v.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_dist_odd_core_dim` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L104-L105

theorem F136SymmetricDesignLeviCore.levi_dist_odd_core_dim (v : Nat) (hv : 3 <= v) :
    (v - 1) + (v - 2) + 3 = 2 * v := by sorry
