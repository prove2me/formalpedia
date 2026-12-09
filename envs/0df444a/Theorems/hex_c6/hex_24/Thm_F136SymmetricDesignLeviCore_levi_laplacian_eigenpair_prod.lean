-- Prove2me | Theorems.hex_c6.hex_24.Thm_F136SymmetricDesignLeviCore_levi_laplacian_eigenpair_prod
-- name    : F136SymmetricDesignLeviCore.levi_laplacian_eigenpair_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:12:24.142107+00:00
-- url     : https://prove2.me/theorems/c6242a75-2871-58aa-9f76-bbd34b4e68c5
-- title:
--   Levi laplacian eigenpair prod: 10. Eigenvalue-pair norm identity in L(Gamma(N)): (k - r)*(k + r) = k^2 - n0 when r^2 = n0
-- statement:
--   10. Eigenvalue-pair norm identity in L(Gamma(N)): (k - r)*(k + r) = k^2 - n0 when r^2 = n0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_laplacian_eigenpair_prod` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L75-L80

theorem F136SymmetricDesignLeviCore.levi_laplacian_eigenpair_prod (k r n0 : Int) (hr : r * r = n0) :
    (k - r) * (k + r) = k * k - n0 := by sorry
