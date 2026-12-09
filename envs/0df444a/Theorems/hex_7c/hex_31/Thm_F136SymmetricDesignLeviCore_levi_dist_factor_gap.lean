-- Prove2me | Theorems.hex_7c.hex_31.Thm_F136SymmetricDesignLeviCore_levi_dist_factor_gap
-- name    : F136SymmetricDesignLeviCore.levi_dist_factor_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:12:42.814838+00:00
-- url     : https://prove2.me/theorems/7c318cd0-c251-54e4-8450-e452990caccf
-- title:
--   Levi dist factor gap: 13. Distance trivial-factor parity coupling: (5*v - 2*k - 2) - (v - 2*k + 2) = 4*(v - 1)
-- statement:
--   13. Distance trivial-factor parity coupling: (5*v - 2*k - 2) - (v - 2*k + 2) = 4*(v - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_dist_factor_gap` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L100-L101

theorem F136SymmetricDesignLeviCore.levi_dist_factor_gap (v k : Int) :
    (5 * v - 2 * k - 2) - (v - 2 * k + 2) = 4 * (v - 1) := by sorry
