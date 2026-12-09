-- Prove2me | Theorems.hex_ae.hex_30.Thm_F136SymmetricDesignLeviCore_complement_design_order_invariant
-- name    : F136SymmetricDesignLeviCore.complement_design_order_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:12:18.730321+00:00
-- url     : https://prove2.me/theorems/ae30f84a-5cbd-5b21-9c2f-76283184fc01
-- title:
--   Complement design order invariant: 9. Complimentary symmetric design parameters: v' = v, k' = v - k, lam' = v - 2k + lam preserve k - lam
-- statement:
--   9. Complimentary symmetric design parameters: v' = v, k' = v - k, lam' = v - 2k + lam preserve k - lam.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.complement_design_order_invariant` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L71-L72

theorem F136SymmetricDesignLeviCore.complement_design_order_invariant (v k lam : Int) :
    (v - k) - (v - 2 * k + lam) = k - lam := by sorry
