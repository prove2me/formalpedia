-- Prove2me | Theorems.hex_cc.hex_66.Thm_F136SymmetricDesignLeviCore_pg2q_design_identity
-- name    : F136SymmetricDesignLeviCore.pg2q_design_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:11:54.380682+00:00
-- url     : https://prove2.me/theorems/cc66b5d5-bfe9-5efe-92cf-83ddb5fe0b7d
-- title:
--   Pg2q design identity: 5. Projective plane PG(2, q) parameters: v = q^2 + q + 1, k = q + 1, lam = 1 => k*(k-1) = v - 1
-- statement:
--   5. Projective plane PG(2, q) parameters: v = q^2 + q + 1, k = q + 1, lam = 1 => k*(k-1) = v - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.pg2q_design_identity` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L34-L37

theorem F136SymmetricDesignLeviCore.pg2q_design_identity (q : Int) :
    (q + 1) * q = (q * q + q + 1) - 1 := by sorry
