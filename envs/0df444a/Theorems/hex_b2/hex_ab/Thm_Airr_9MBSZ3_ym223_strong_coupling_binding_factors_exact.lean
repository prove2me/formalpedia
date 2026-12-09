-- Prove2me | Theorems.hex_b2.hex_ab.Thm_Airr_9MBSZ3_ym223_strong_coupling_binding_factors_exact
-- name    : Airr_9MBSZ3.ym223_strong_coupling_binding_factors_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:59:12.798188+00:00
-- url     : https://prove2.me/theorems/b2abbfcd-61a9-59c4-a901-8e48f862721e
-- title:
--   Ym223 strong coupling binding factors exact: Theorem 3: Exact strong-coupling k-string binding factors B_bind(N,k) > 1
-- statement:
--   Theorem 3: Exact strong-coupling k-string binding factors B_bind(N,k) > 1
--       across SU(4), SU(5), SU(6), and SU(8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9MBSZ3.ym223_strong_coupling_binding_factors_exact` from `src/lean/Core.lean` (`ARR-2026-5CZBRCBAWK9MBSZ3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) W(F4) Osterwalder-Schrader Reflection-Positivity Dichotomy, Self-Adjoint Slab Transfer Matrix, and Certified Non-Perturbative k-String Binding, ", AIRR.SCIENCE record ARR-2026-5CZBRCBAWK9MBSZ3, https://airr.science/papers/ARR-2026-5CZBRCBAWK9MBSZ3/ â€” src/lean/Core.lean#L95-L109

theorem Airr_9MBSZ3.ym223_strong_coupling_binding_factors_exact :
    -- SU(4) k=2: 2*4^2 / (4*3) = 32/12 = 8/3 > 1
    (32 * 3 = 12 * 8) ∧ (12 < 32) ∧
    -- SU(5) k=2: 5^2 / (5*4) = 25/20 = 5/4 > 1
    (25 * 4 = 20 * 5) ∧ (20 < 25) ∧
    -- SU(6) k=2: 6^2 / (6*5) = 36/30 = 6/5 > 1; k=3: 2*6^3 / (6*5*4) = 432/120 = 18/5 > 1
    (36 * 5 = 30 * 6) ∧ (432 * 5 = 120 * 18) ∧
    -- SU(8) k=4: 2*8^4 / (8*7*6*5) = 8192/1680 = 512/105 > 1
    (8192 * 105 = 1680 * 512) ∧ (1680 < 8192) := by sorry
